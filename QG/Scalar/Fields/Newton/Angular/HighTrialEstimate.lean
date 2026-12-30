import QG.Scalar.Fields.Newton.Angular.HighPhysicalEstimate
import QG.Scalar.Fields.Newton.Readings.HighPhaseHamiltonian
import QG.Scalar.Fields.Newton.Angular.HighRowSum

/-! Uniform estimates for the actual signed interaction at each dyad
and on the fixed live list of an incident centre. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Laboratory Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet (freeSpace)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private abbrev E := ↥freeSpace

variable {c : Constants} {M : UpperMesh} {a C₀ : ℝ} {x : Realized c}
    {k : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a k} (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- The single row represents the signed scalar on all physical
variations. Its gradient, commutators and two weak jets use one price,
uniform even at the endpoints of the mass interval. -/
theorem high_trial_estimate (hP : P.controls) (hC₀ : 0 < C₀)
    (hRadius : 3 * Real.sqrt (c.mass*a) ≤ (high_price_edge c).choose)
    (hWidth : Tendsto ℓ atTop atTop)
    (hScale : ∀ᶠ j : ℕ in atTop, (4*c.length^2/c.mass/(a/8))*(j:ℝ)^2 ≤ ℓ j)
    (hAngular : HighTrialAngular d P) {m : ℕ} (hm : 6 ≤ m) :
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∀ᶠ i : ℕ in atTop, ∀ {L : ℝ} (hL : 0 < L),
      1 ≤ L / scale i →
      let V := highTrialRow d P hL i
      HighPhasePrice {z : E | ‖z‖ ≤ min 1 (newtonPhaseRadius c a)} V ∧
      (∀ {f : Amp}, Amplitude f → ∀ hy : X 2 (toEnergy c f),
        V (trialStrongPoint hy) = newtonSignedValue d P f L i) ∧
      ∀ {y : Amp}, SmoothEnergy y → xNorm m y ≤ δ →
      ∀ {R : ℝ}, 1 ≤ R → xNorm 0 y * R ^ m = xNorm m y → xNorm 2 y ≤ 2 * xNorm 0 y * R ^ 2 →
        HighRowEstimate m y R D (newtonGradient V) := by
  have hTop : Tendsto (fun i => d.windows.stage (scale i)) atTop atTop :=
    d.windows.unbounded.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  obtain ⟨δ,D,hδ,hD,hPhysical⟩ := high_physical_estimate c hm A.a_pos hC₀ P.positive
  have hUnit := min_le_left (1:ℝ) (newtonPhaseRadius c a)
  refine ⟨δ,D,hδ,hD,?_⟩
  filter_upwards [eventually_ge_atTop k,hTop.eventually hPhysical,hTop.eventually hScale,
    high_phase_row d P hWidth hRadius (min_le_right _ _) hUnit] with i hi hEstimate hWide hRow
  intro L hL hs V
  obtain ⟨u,hBand,hValue,hj,hℓ,hEq,hBase,hInv,hCorr,_⟩ := hRow hL hs
  let j := d.windows.stage (scale i)
  let J : {j : ℕ // P.first ≤ j} := ⟨j,hj⟩
  have hV : (fun z => movingOrderedWaitTaylorMassProfile c a
      (L / scale i * strongFree z)^2 * u z) = V :=
    (funext hEq).trans (high_trial_row_eq d P hL hi hj).symm
  refine ⟨hV ▸ high_price_cut c A.a_pos (L / scale i) hUnit hBand.1, ?_, ?_⟩
  · intro f hf hy
    exact (congrFun hV (trialStrongPoint hy)).symm.trans (hValue hf hy)
  have hb : 1 ≤ (b j : ℝ) := Nat.one_le_cast.mpr
    (Nat.one_le_iff_ne_zero.mpr (Nat.cast_pos.mp (P.lower j hj)).ne')
  dsimp only [V]
  rw [high_trial_row_eq d P hL hi hj]
  intro y
  exact hEstimate d A.profiles i rfl (congrArg CellRegion.Profiles.step P.profiles)
    (congrArg CellRegion.Profiles.turn P.profiles) (congrArg CellRegion.Profiles.lambda P.profiles)
    hL (P.start.trans hj) (P.lower j hj) (P.upper j hj) (P.widths j hj) hb hs hWide
    (P.words J) (hP J) (A.profiles.epsilon_pos j) (hAngular J) hUnit hBase hInv hCorr.1 (y := y)

/-- Neither the live list nor the Hamiltonian depends on the order.
Only the allowed radius, price and onset do. -/
theorem high_trial_sum_estimate (hP : P.controls) (hC₀ : 0 < C₀)
    (hRadius : 3 * Real.sqrt (c.mass*a) ≤ (high_price_edge c).choose)
    (hWidth : Tendsto ℓ atTop atTop)
    (hScale : ∀ᶠ j : ℕ in atTop, (4*c.length^2/c.mass/(a/8))*(j:ℝ)^2 ≤ ℓ j)
    (hAngular : HighTrialAngular d P) {m : ℕ} (hm : 6 ≤ m) :
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 0 < L) {e : ℝ} {B : Finset ℕ}, e ≤ c.mass*a/4 →
      L^(99/100:ℝ) ≤ L*e → HighLive (c.mass*a) (L*e) B →
      ∀ y, SmoothEnergy y → xNorm m y ≤ δ →
      ∃ R, 1 ≤ R ∧ xNorm 0 y * R ^ m = xNorm m y ∧
        HighRowEstimate m y R D (newtonGradient (fun z => ∑ i ∈ B, highTrialRow d P hL i z)) := by
  have ha := mul_pos (planck_pos c) A.a_pos
  obtain ⟨δ,D,hδ,hD,hRows⟩ :=
    high_trial_estimate d P hP hC₀ hRadius hWidth hScale hAngular hm
  obtain ⟨N,hN⟩ := eventually_atTop.mp hRows
  refine ⟨δ,2*D,hδ,by positivity,?_⟩
  filter_upwards [high_live_scales ha N] with L hLiveScale
  intro hL e B he hd hLive y hy hSmall
  have hs := hLiveScale he hd hLive
  obtain ⟨R,hR,hEq,hTwo⟩ := high_row_scale (by omega : 2 ≤ m) hy
  have hRow (i : ℕ) (hi : i ∈ B) := hN i (hs i hi).1 hL (hs i hi).2
  have hSum := high_row_sum B (V := highTrialRow d P hL)
    (fun i hi => (hRow i hi).1) (fun i hi => (hRow i hi).2.2 hy hSmall hR hEq hTwo)
  have hCard : (B.card:ℝ) ≤ 2 := by exact_mod_cast hLive.card ha
  exact ⟨R,hR,hEq,hSum.mono (mul_le_mul_of_nonneg_right hCard hD.le)⟩

end QG.Scalar.Fields
