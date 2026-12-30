import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Tactic

/-! Energy comparison along the entire signed time interval. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

set_option autoImplicit false

/-- A positive energy comparable to the squared tangent norm, with a small
work bound over the signed time interval, controls that norm at any two times. -/
theorem high_symmetrized_energy {t δ : ℝ} {N A : ℝ → ℝ}
    (hd : 0 ≤ δ) (hSize : 4 * |t| * δ ≤ 1)
    (hN : ∀ s ∈ uIcc 0 t, 0 ≤ N s)
    (hA : ∀ s ∈ uIcc 0 t, 3 / 4 * (N s)^2 ≤ A s ∧ A s ≤ 5 / 4 * (N s)^2)
    (hD : ∀ s ∈ uIcc 0 t, ∃ d : ℝ, HasDerivAt A d s ∧ |d| ≤ δ * (N s)^2)
    (r s : ℝ) (hr : r ∈ uIcc 0 t) (hs : s ∈ uIcc 0 t) : N s ≤ 2 * N r := by
  have hCont : ContinuousOn A (uIcc 0 t) := fun q hq =>
    (hD q hq).choose_spec.1.continuousAt.continuousWithinAt
  obtain ⟨p, hp, hMax⟩ := isCompact_uIcc.exists_isMaxOn ⟨r, hr⟩ hCont
  have hPeakNonneg : 0 ≤ A p := (by positivity : 0 ≤ 3 / 4 * (N p)^2).trans (hA p hp).1
  have hDiff (q : ℝ) (hq : q ∈ uIcc 0 t) : DifferentiableAt ℝ A q :=
    (hD q hq).choose_spec.1.differentiableAt
  have hSpeed (q : ℝ) (hq : q ∈ uIcc 0 t) :
      ‖deriv A q‖ ≤ δ * (4 / 3 * A p) := by
    obtain ⟨d, hDer, hBound⟩ := hD q hq
    rw [hDer.deriv, Real.norm_eq_abs]
    refine hBound.trans (mul_le_mul_of_nonneg_left ?_ hd)
    linarith only [(hA q hq).1, isMaxOn_iff.mp hMax q hq]
  have hMean := (convex_uIcc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_deriv_le
    hDiff hSpeed hr hp
  have hTime : |p - r| ≤ |t| := by
    simpa only [sub_zero] using abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hr hp)
  have hDrift : A p - A r ≤ A p / 3 := calc
    _ ≤ |A p - A r| := le_abs_self _
    _ ≤ δ * (4 / 3 * A p) * |p - r| := by
      simpa only [Real.norm_eq_abs] using hMean
    _ ≤ δ * (4 / 3 * A p) * |t| := mul_le_mul_of_nonneg_left hTime (by positivity)
    _ ≤ A p / 3 := by nlinarith only [mul_le_mul_of_nonneg_right hSize hPeakNonneg]
  apply (sq_le_sq₀ (hN s hs) (mul_nonneg (by norm_num) (hN r hr))).mp
  nlinarith only [(hA s hs).1, isMaxOn_iff.mp hMax s hs, hDrift, (hA r hr).2, sq_nonneg (N r)]

end QG.Scalar.Fields
