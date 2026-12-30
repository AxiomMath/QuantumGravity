import QG.Scalar.Fields.Newton.Activation.NewtonSignedTrialRows
import QG.Scalar.Geometry.Dirichlet.EnergyPlanes
import QG.Scalar.Geometry.Normalization.Vacuum
import QG.Scalar.Laboratory.Newton.Flow.NewtonDilationPairing
import QG.Scalar.Laboratory.Newton.Flow.NewtonMiddlePair
import QG.Scalar.Laboratory.Newton.Densities.NewtonScaledRow
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedLabel

/-! The Stone label of each signed row is fixed by the physical
gradient of the finite-scale Hamiltonian on the same reference collar. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Canonical.BH.RegularFlow (coordinates)
open Geometry.Dirichlet (freeSpace amplitude_norm_of_X x_sub)
open QG.Scalar.Geometry (x_smul xNorm_add_le coordinates_add coordinates_smul energy_ray_ball)
open QG.Scalar.Laboratory (NewtonTrialFits newtonTrialCentres newton_trial_centres
  newtonSignedValue NewtonSignedRow newtonWindowCost newtonSignedLabel newton_signed_label_pair
  newtonGradient newtonPhysicalRow NewtonKernelPair newton_energy_label newton_dilated_pair
  newton_cut_middle_pair newton_scaled_row newton_physical_row newtonPhaseDilation)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open private near_dyad_tail from QG.Scalar.Fields.Transfers.NewtonNearOrdinary

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000

variable {c : Constants} {b : ℕ → ℕ} {ℓ C : ℕ → ℝ} {C₀ : ℝ}

private theorem physical_row_pair {x : Realized c} {M : UpperMesh} {a : ℝ} {m : ℕ}
    (d : Design c M) {A : CellRegion.Data x d.windows a m}
    (P : EinsteinStages A (fun j => b j) ℓ C₀) (hℓ : Tendsto ℓ atTop atTop) :
    ∀ᶠ i : ℕ in atTop, ∀ {L : ℝ} (hL : 0 < L), NewtonKernelPair (newtonPhysicalRow d P hL i) := by
  have stage : Tendsto (fun i => d.windows.stage (scale i)) atTop atTop :=
    d.windows.unbounded.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  filter_upwards [eventually_ge_atTop m,stage.eventually (newton_cut_middle_pair d P hℓ)]
    with i hi hPair L hL
  have hs := div_pos hL (by unfold scale; positivity : 0 < scale i)
  rw [newton_scaled_row d P hL hi]
  exact NewtonKernelPair.of_exists fun z =>
    ⟨_,newton_dilated_pair hs (hPair (P.onset i hi).choose (newtonPhaseDilation hs z))⟩

private theorem physical_label_derivative {F : ↥freeSpace → ℝ} (hF : NewtonKernelPair F)
    {B : Amp → ℝ} {p : Amp} (hp : X 2 p) {r ρ : ℝ}
    (hB : ∀ {x : Amp}, Amplitude x → ∀ hx : X 2 (toEnergy c x),
      xNorm 2 (toEnergy c x) ≤ r → normAmp (toEnergy c x - p) ≤ ρ →
      B x = F (trialStrongPoint hx))
    {f : Amp} (hf : Amplitude f) (hy : X 2 (toEnergy c f))
    (hSize : xNorm 2 (toEnergy c f) < r) (hNear : xNorm 2 (toEnergy c f - p) < ρ)
    {g : Amp} (hg : X 2 g) (hGrad : trialStrongPoint hg = newtonGradient F (trialStrongPoint hy))
    (h : Amp) (hh : Amplitude h) (hw : ∀ u, Amplitude (weightAmp (labelWeight u) h)) :
    HasDerivAt (fun s : ℝ => B (f + s • h)) (-2 * (pairAmp (newtonSignedLabel c g) h).im) 0 := by
  have hv := (newton_energy_label c 2 hh (hw 3)).1
  let y := trialStrongPoint hy
  let v := trialStrongPoint hv
  have line : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  have hd : HasDerivAt (fun s : ℝ => F (y + s • v))
      (trialWeakPhasePair (newtonGradient F (trialStrongPoint hy)) (trialStrongPoint hv)) 0 :=
    (hF y).comp_hasDerivAt_of_eq 0 line (by simp)
  rw [← hGrad,trialWeakPhasePair_physical,← newton_signed_label_pair] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [energy_ray_ball ⟨hy,hSize⟩ hv,energy_ray_ball ⟨x_sub hy hp,hNear⟩ hv]
    with s hs hs'
  have hE : toEnergy c (f + s • h) = toEnergy c f + s • toEnergy c h := by
    funext k
    simp only [toEnergy,weightedAmp,Pi.add_apply,Pi.smul_apply,smul_add]
    rw [smul_comm (Real.sqrt (c.hbar * ‖k‖)) s]
  have hx : X 2 (toEnergy c (f + s • h)) := hE.symm ▸ hs.1
  have hDist : normAmp (toEnergy c (f + s • h) - p) ≤ ρ := by
    rw [hE,add_sub_right_comm]
    exact (amplitude_norm_of_X hs'.1).2.trans hs'.2.le
  rw [hB (amplitude_add hf (line_valid hh s)) hx (by rw [hE]; exact hs.2.le) hDist]
  apply congrArg F
  apply Subtype.ext
  change coordinates 2 (toEnergy c (f + s • h)) =
    coordinates 2 (toEnergy c f) + s • coordinates 2 (toEnergy c h)
  rw [hE,coordinates_add hy (x_smul s hv),coordinates_smul s hv]

variable {A : CollisionData} (S : RadialRegistration.Selection c A)
  (trial : ChosenTrial S.fit completedSectors b ℓ C₀)

/-- One row coefficient and one order-two radius work on each entire
signed flight. Any representative of the physical gradient gives the
correct Stone operator and automatically has every label weight. -/
theorem newton_signed_gradient (ha : S.blocks.a ≤ 1)
    (hb : Tendsto b atTop atTop) (hslow : ∀ᶠ j in atTop, b j ≤ j)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows S.blocks.trialPower)
    (paid : ∀ᶠ j : ℕ in atTop, newtonRowRate c S.blocks.a C₀ b ℓ C j ≤ |rate j|)
    (raw : NewtonRawRows c S.blocks.a b ℓ C)
    {F : Chart c} (e : Canonical.Evolution F) (T : History → Tangent) (δ : ℝ) :
    NewtonTrialFits e T δ (fun z _ t =>
      ∀ R : ℝ, ∃ K ≥ (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      ∀ p ∈ newtonTrialCentres e z t, ∀ {f : Amp}, Amplitude f →
        (∀ u, Amplitude (weightAmp (labelWeight u) f)) →
        normAmp (weightAmp (labelWeight 322) f) ≤ R →
        ∀ hy : X 2 (toEnergy c f), xNorm 2 (toEnergy c f - p) ≤ ρ →
        let m := normAmp (toEnergy c f)^2
        ∀ i : ℕ, L*m/4 ≤ c.mass*S.blocks.a*scale i → c.mass*S.blocks.a*scale i ≤ 4*(L*m) →
          ∀ {g : Amp} (hg : X 2 g), trialStrongPoint hg =
            newtonGradient (newtonPhysicalRow S.design trial.stages hL i) (trialStrongPoint hy) →
          let D := newtonSignedLabel c g
          NewtonSignedRow c completedSectors (trial.stages.rows S.design i) L
            (K * (1 + |rate (S.design.windows.stage (scale i))|))
            (newtonSignedValue S.design trial.stages f L i) f D ∧
          ∀ u, Amplitude (weightAmp (labelWeight u) D)) := by
  let r := Real.sqrt (c.mass*S.blocks.a)/(4*(1+c.length^2))
  have hma := mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) S.fit.region.a_pos
  have hr : 0 < r := by unfold r; positivity
  intro a q f₀ V hCal
  filter_upwards [newton_trial_centres S.design trial.stages trial.bounds trial.controls
    trial.positive ha trial.margin hb hslow trial.width completedSectors rfl e T δ (half_pos hr)
    a q f₀ V hCal,
    newton_signed_trial_rows S trial ha hb hslow windows paid raw e T δ a q f₀ V hCal]
    with y good rows hα ht z h hz he R
  obtain ⟨hQ,hc,hBounds,_⟩ := good hα ht z h hz he
  obtain ⟨K,hK,w,hw,run⟩ := rows hα ht z h hz he R
  obtain ⟨u,hu,eq⟩ := newton_physical_row S.design trial.stages hb trial.width hQ hc
    (fun p hp => (hBounds p hp).1)
  obtain ⟨lo,hlo,hi,_,v,hv,range⟩ := newton_energy_range hQ hc
  let ρ := min (min w v) (min (u/2) (r/4))
  have hρ : 0 < ρ := lt_min (lt_min hw hv) (lt_min (half_pos hu) (by positivity))
  obtain ⟨hρw,hρv⟩ := le_min_iff.mp (show ρ ≤ min w v from min_le_left _ _)
  obtain ⟨hρu,hρr⟩ := le_min_iff.mp (show ρ ≤ min (u/2) (r/4) from min_le_right _ _)
  refine ⟨K,hK,ρ,hρ,?_⟩
  filter_upwards [run,eq,near_dyad_tail (B := hi) hlo hma
    (physical_row_pair S.design trial.stages trial.width)] with L use row late
  intro hL p hp f hf hWeights hR hy hNear m i hLeft hRight g hg hGrad D
  obtain ⟨hpX,hSize⟩ := (hBounds p hp).2
  have hDist := (amplitude_norm_of_X (x_sub hy hpX)).2.trans (hNear.trans hρv)
  have hRange := range _ hp (amplitude_norm_of_X hy).1 hDist
  have pair := (late m hRange i ⟨hLeft,hRight⟩).1 hL
  have small : xNorm 2 (toEnergy c f) < r := by
    have hAdd := xNorm_add_le (x_sub hy hpX) hpX
    rw [sub_add_cancel] at hAdd
    linarith only [hAdd,hNear,hρr,hSize,hr]
  apply (use p hp hf hWeights hR hy (hNear.trans hρw) i hLeft hRight).2 D
    (amplitude_smul _ (Geometry.toEnergy_X_two c hg).1)
  exact physical_label_derivative pair hpX (fun hx hX hs hd => row hL p hp hx hX hs hd i)
    hf hy small (by linarith only [hNear,hρu,hu]) hg hGrad

end QG.Scalar.Fields
