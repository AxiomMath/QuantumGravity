import QG.Scalar.Dynamics.Einstein.MovingFrames.MovingFlux

/-! A relative amplitude neighbourhood with a uniform flux margin. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private moving_flux_component_bound from QG.Scalar.Dynamics.Einstein.MovingFrames.MovingFlux

set_option autoImplicit false

/-- A sufficiently small relative perturbation of a positive zero-flux
amplitude remains positive and satisfies the quarter-energy flux bound. -/
theorem newton_flux_margin :
    ∃ ε > (0 : ℝ), ∀ {y x : Amp}, Amplitude y → Amplitude x →
      0 < normAmp y → flux y = 0 → normAmp (x - y) ≤ ε * normAmp y →
      0 < normAmp x ∧ ‖flux x‖ ≤ normAmp x ^ 2 / 4 := by
  refine ⟨1 / 64, by norm_num, ?_⟩
  intro y x hy hx hyPos hyZero hNear
  have hNormDiff : |normAmp x - normAmp y| ≤ normAmp (x - y) := by
    rw [← ampLp_norm hx, ← ampLp_norm hy, ← ampLp_norm (amplitude_sub hx hy), ampLp_sub hx hy]
    exact abs_norm_sub_norm_le _ _
  have hyBound : normAmp y ≤ 2 * normAmp x := by
    linarith only [(abs_le.mp hNormDiff).1, hNear, hyPos]
  have hxPos : 0 < normAmp x := by linarith only [hyBound, hyPos]
  have hDiff : normAmp (x - y) ≤ normAmp x / 32 := by linarith only [hNear, hyBound]
  have hCoord (j : Axis) : ‖flux x j‖ ≤ normAmp x ^ 2 / 8 := by
    have h := moving_flux_component_bound j hx hy
    rw [hyZero, PiLp.zero_apply, sub_zero] at h
    rw [Real.norm_eq_abs]
    calc
      _ ≤ (normAmp x + normAmp y) * normAmp (x - y) := h
      _ ≤ (3 * normAmp x) * (normAmp x / 32) :=
        mul_le_mul (by linarith only [hyBound]) hDiff (Real.sqrt_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith only [sq_nonneg (normAmp x)]
  refine ⟨hxPos, le_of_sq_le_sq ?_ (by positivity)⟩
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _ : Axis, (normAmp x ^ 2 / 8) ^ 2 :=
      Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hCoord j) 2
    _ = 3 * (normAmp x ^ 2 / 8) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    _ ≤ _ := by nlinarith only [sq_nonneg (normAmp x ^ 2)]

end QG.Scalar.Laboratory
