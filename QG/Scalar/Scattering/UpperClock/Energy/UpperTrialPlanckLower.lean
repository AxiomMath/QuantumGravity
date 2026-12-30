import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckSum

/-! On the nonzero physical exterior, the small Taylor cap alone pays
the local cone test for every amplitude with a half-energy flux margin. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition Fields Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet (amplitude_norm_of_X)
open private opening_radii from QG.Scalar.Fields.Newton.Spin.NewtonWickLimit

set_option autoImplicit false
set_option maxRecDepth 8192

private theorem trialPlanckLower_price {m a E D : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hE : 5/8*(m*a) < E) (hD : E/2 ≤ D) :
    m^3/230400*a^3/2 ≤ E^2 * D := by
  have hu : 0 ≤ 5/8*(m*a) := by positivity
  calc
    _ ≤ (5/8*(m*a))^3 / 2 := by
      rw [mul_pow, mul_pow]
      linarith only [show 0 ≤ m^3*a^3 by positivity]
    _ ≤ E^3 / 2 := div_le_div_of_nonneg_right (pow_le_pow_left₀ hu hE.le 3) (by norm_num)
    _ = E^2 * (E / 2) := by ring
    _ ≤ E^2 * D := mul_le_mul_of_nonneg_left hD (sq_nonneg _)

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A b ℓ C₀)

set_option maxHeartbeats 900000 in
/-- Both raw copies, including their localized bias, obey the lower
bound at every active index with localization width at least one. -/
theorem trialPlanckLower (hP : P.controls)
    (hSmall : newtonOpeningBudget c * Real.sqrt a ≤ min 1 P.b₀)
    {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) (hy : X 2 (toEnergy c f))
    (hY : xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass*a)/4)
    (hflux : ‖flux (toEnergy c f)‖ ≤ normAmp (toEnergy c f)^2 / 2)
    (i : ℕ) (hi : 1 ≤ ℓ (d.windows.stage (scale i)))
    (hactive : newtonGramValue d A f L i ≠ 0) (q : ℝ) :
    let z := trialOrderedShellAmplitude (scale i/L) (toEnergy c f)
    (-((normAmp z ^ 2)^2 * trialOrderedPhysicalDefect z)) ≤
      (newtonDyadWick d a b ℓ f L i q).1 := by
  intro z
  have hr : 0 < scale i := by unfold scale; positivity
  have hs := div_pos hr hL
  have he := (amplitude_norm_of_X hy).1
  have hMass : movingOrderedWaitTaylorMassProfile c a
      (L/scale i * normAmp (toEnergy c f)^2) ≠ 0 := by
    unfold newtonGramValue at hactive
    exact left_ne_zero_of_mul hactive
  have hcap := newton_wick_margin A.a_pos (opening_radii hSmall).1 b ℓ _ hi hL hr hf hy hY hMass q
  rw [hP.b₀_eq] at hcap
  obtain ⟨hscale,hdef⟩ := trialOrderedShellAmplitude_scaling hs he
  have hD : normAmp z ^ 2 / 2 ≤ trialOrderedPhysicalDefect z := by
    apply le_of_mul_le_mul_left _ hs
    rw [← mul_div_assoc, hscale, hdef, trialOrderedPhysicalDefect]
    linarith only [hflux]
  have hE : 5/8*(c.mass*a) < normAmp z ^ 2 := by
    have h : normAmp z ^ 2 = L / scale i * normAmp (toEnergy c f)^2 := by
      rw [← inv_div, ← hscale, inv_mul_cancel_left₀ hs.ne']
    rw [h]
    exact (movingOrderedWaitTaylorMassProfile_support c A.a_pos hMass).1
  exact (abs_le.mp (hcap.trans (trialPlanckLower_price (planck_pos c) A.a_pos hE hD))).1

end QG.Scalar.Scattering
