import QG.Scalar.Fields.Newton.Evolution.HighLiveShell
import QG.Scalar.Fields.Newton.Cubic.HighOrbitGap
import QG.Scalar.Fields.Newton.Cubic.NewtonShearedWick
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitStepSelect

/-! The signed Hamiltonian on the incident bank converges to the energy
of the unsheared orbit. The same five-shell test applies to reached
centres with a bounded label, without a choice of pulse or history. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open Canonical Canonical.BH.RegularFlow
open QG.Scalar.Geometry (lower_X xNorm_eq_of_ae)
open QG.Scalar.Geometry.Dirichlet (einsteinStationary xNorm_zero_eq_normAmp x_sub)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Laboratory (newtonSignedValue newtonStrongCentre)
open private X_ae toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private wick_sum from QG.Scalar.Laboratory.NewtonMomentumWick
open private centre_bound_le from QG.Scalar.Fields.Newton.Spin.NewtonCentreLimit

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

include trial in
private theorem orbit_wick {v : Amp} (hv : SmoothEnergy v)
    (hSize : xNorm 6 v ≤ (newton_shear_margin c S.blocks.a_pos).choose)
    (hPos : 0 < normAmp (newtonStrongCentre c v)) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > (0 : ℝ), ∀ᶠ L in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) → X 2 (toEnergy c f) →
      normAmp (weightAmp (labelWeight 17) f) ≤ R →
      xNorm 2 (toEnergy c f - newtonStrongCentre c v) ≤ ρ →
      QG.Scalar.Laboratory.NewtonWickCentre S.design trial.stages f L ((einsteinStationary c).E v) η := by
  obtain ⟨hX,hY,hRatio⟩ := (newton_shear_margin c S.blocks.a_pos).choose_spec.2 hv hSize
  have hy := ((QG.Scalar.Laboratory.newton_strong_centre c).choose_spec.2 (hv 2)).1
  apply newton_wick_uniform S.design trial.stages
  intro f hf hlim
  refine newton_wick_centre_of_remainder S.design trial.stages completedSectors rfl trial.controls
    trial.positive trial.unbounded trial.width trial.cost trial.margin hy hPos hY ?_ f hf hlim η hη
  intro s hs hu
  have rem := QG.Scalar.Laboratory.newton_scaled_remainder S.blocks.a_pos trial.margin hv hX
    (hY.le.trans (centre_bound_le c S.blocks.a)) hRatio hs hu
  dsimp only at rem
  rw [QG.Scalar.Laboratory.newton_point_eq (dilatedEnergy_X_of_pos (zero_lt_one.trans_le hs) hy).1] at rem
  exact rem

/-- The incident live sum on every sequence with a fixed positive gap
has the stationary limit at the inverse shear. The sum uses the exact
physical signs and both actual lower edges. -/
theorem high_orbit_scalar {L : ℕ → ℝ} {p : ℕ → Amp} {v : Amp} {B : ℕ → Finset ℕ}
    (hL : Tendsto L atTop atTop) (hx : BroadEntry c L (fun _ => 1) p) (hGap : OrbitGap c p)
    (hv : SmoothEnergy v) (hSize : xNorm 6 v ≤ (newton_shear_margin c S.blocks.a_pos).choose)
    (hLim : Tendsto (fun n => xNorm 2 (toEnergy c (p n) - newtonStrongCentre c v)) atTop (𝓝 0))
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (p n))^2) (B n)) :
    let y := fun n => toEnergy c (p n)
    Tendsto (fun n => xNorm 0 (y n)^2 + ∑ i ∈ B n,
      newtonSignedValue S.design trial.stages (toAmp c (y n)) (L n) i)
      atTop (𝓝 ((einsteinStationary c).E v)) := by
  intro y
  let z := newtonStrongCentre c v
  let f n := toAmp c (y n)
  have hy := (orbit_entry_labels S.design.windows hL hx).1
  have hz : X 2 z := ((QG.Scalar.Laboratory.newton_strong_centre c).choose_spec.2 (hv 2)).1
  have h₀ : Tendsto (fun n => xNorm 0 (y n - z)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_) hLim
    exact (lower_X (by decide : 0 ≤ 2) (x_sub (hy.smooth n 2) hz)).2
  have hNorm := orbit_norm_limit (fun n => hy.smooth n 0) (lower_X (by decide : 0 ≤ 2) hz).1 h₀
  obtain ⟨δ,hδ,hGap⟩ := hGap
  have hFloor : ∀ᶠ n in atTop, δ ≤ xNorm 0 (y n)^2 :=
    hGap.mono fun _ h => h.trans (sub_le_self _ (norm_nonneg _))
  have hPos : 0 < normAmp z := by
    have h := hδ.trans_le (ge_of_tendsto (hNorm.pow 2) hFloor)
    rw [xNorm_zero_eq_normAmp] at h
    exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm (fun he => by simp [he] at h))
  have hf := orbit_bounded_input (orbit_entry_energy hx)
  obtain ⟨R,_,hR⟩ := hf.size 17
  have hLarge : ∀ᶠ n in atTop, 2 * (c.mass*S.blocks.a) ≤ L n*xNorm 0 (y n)^2 := by
    filter_upwards [hFloor,hL.eventually_ge_atTop (2 * (c.mass*S.blocks.a)/δ),
      hL.eventually_ge_atTop 0] with n he hn hl
    exact ((div_le_iff₀ hδ).mp hn).trans (mul_le_mul_of_nonneg_left he hl)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ρ,hρ,hW⟩ := orbit_wick S trial hv hSize hPos R (div_pos hε (by norm_num : (0:ℝ) < 6))
  filter_upwards [hLive,hLarge,hR,hL.eventually hW,hLim.eventually_le_const hρ,
    hL.eventually_gt_atTop 0] with n hB hn hR hW hNear hl
  have hEq : toEnergy c (f n) =ᵐ[volume] y n := toEnergy_toAmp c _
  have hE : normAmp (toEnergy c (f n))^2 = xNorm 0 (y n)^2 := by
    rw [← xNorm_zero_eq_normAmp,xNorm_eq_of_ae 0 hEq]
  have hTest := hW (f := f n) (hf.valid n) (hf.weighted n) (X_ae (hy.smooth n 2) hEq.symm)
    (by simpa only [mul_one] using hR)
    ((xNorm_eq_of_ae 2 (hEq.sub EventuallyEq.rfl)).trans_le hNear)
  unfold QG.Scalar.Laboratory.NewtonWickCentre at hTest
  rw [hE] at hTest
  have hd := (mul_pos (by norm_num : (0:ℝ) < 2) trial.bounds.scale_pos).trans_le hn
  obtain ⟨I,hCard,hI,_⟩ := newton_far_shell trial.bounds hd
  have hStay : L n*xNorm 0 (y n)^2 ∈ Icc (31/32*(L n*xNorm 0 (y n)^2))
      (33/32*(L n*xNorm 0 (y n)^2)) := by constructor <;> linarith only [hd]
  rw [Real.dist_eq, high_live_value S trial hl.le (y := y n) hB hd hStay hI]
  refine lt_of_le_of_lt (wick_sum trial.bounds.scale_pos hn (show 0 ≤ ε/6 by positivity)
    (newtonSignedValue S.design trial.stages (f n) (L n)) I hCard hI
    (fun i hi => (hTest i ((hI i).mp hi)).2)) ?_
  linarith only [hε]

end QG.Scalar.Fields
