import QG.Scalar.Integration.Placement.RegisteredCutAlgebra

/-! The lowering head has costs 1 and 5/3 in its two directions.
Both estimates use the whole source resolution, including zero
strips, and allow a different energy scale on each label. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap

namespace QG.Scalar.Integration.CutGrowth

open ScalarModel

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {H : Hilbert} {A : Spectrum H} {a b : ℝ}

theorem ratio (ha : 0 < a) (hb : 0 ≤ b) {r : ℝ} (hr : 0 ≤ r) {α : ℝ} (hα : 0 ≤ α) :
    1 + b * r ^ α ≤ (1 + b / a ^ α) * (1 + a * r) ^ α := by
  have hx := mul_nonneg ha.le hr
  have hy := Real.rpow_le_rpow hx (le_add_of_nonneg_left zero_le_one) hα
  have h₁ := Real.one_le_rpow (le_add_of_nonneg_right hx) hα
  have h₂ := mul_le_mul_of_nonneg_left hy (div_nonneg hb (Real.rpow_nonneg ha.le α))
  rw [Real.mul_rpow ha.le hr, ← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos ha _).ne'] at h₂
  rw [add_mul, one_mul]
  exact add_le_add h₁ h₂

theorem linear_ratio (ha : 0 < a) (hb : 0 ≤ b) {r : ℝ} (hr : 0 ≤ r) :
    1 + b * r ≤ (1 + b / a) * (1 + a * r) ^ (1 : ℝ) := by
  simpa only [Real.rpow_one] using ratio ha hb hr zero_le_one

/-- The source band starts at a·r and ends at b·r^(5/3).
The target has the same lower bound and upper bound b·r. -/
theorem paired {ι : Type} (A : Spectrum H) (V P : Op H)
    (hP : IsStarProjection P) (fixed : V * P = V) (E : ι → Op H)
    (hE : ∀ i, IsStarProjection (E i)) (hSum : ∀ v, HasSum (fun i => E i v) (P v))
    (ha : 0 < a) (hb : 0 ≤ b)
    (h : ∀ i, E i = 0 ∨ ∃ r ≥ (0 : ℝ),
      A.P (Icc (a * r) (b * r ^ (5 / 3 : ℝ))) * E i = E i ∧
      A.P (Icc (a * r) (b * r)) * (V * E i) = V * E i) :
    CutGrowth A V 1 ∧ CutGrowth A V.adjoint (5 / 3) := by
  let F i := V * E i
  have sum (v : H.E) : HasSum (fun i => F i v) (V v) := by
    have hs := (hSum v).mapL V
    change HasSum (fun i => F i v) ((V * P) v) at hs
    rwa [fixed] at hs
  have adj (i : ι) : (F i).adjoint = E i * V.adjoint := by
    simp only [F, ← star_eq_adjoint, star_mul, (hE i).isSelfAdjoint.star_eq]
  have sumAdj v : HasSum (fun i => (F i).adjoint v) (V.adjoint v) := by
    have he : P * V.adjoint = V.adjoint := by
      simpa only [← star_eq_adjoint, star_mul, hP.isSelfAdjoint.star_eq] using congrArg star fixed
    have hs := hSum (V.adjoint v)
    rw [show P (V.adjoint v) = V.adjoint v from DFunLike.congr_fun he v] at hs
    exact hs.congr_fun fun i => DFunLike.congr_fun (adj i) v
  constructor
  · have hC : 1 ≤ 1 + b / a := le_add_of_nonneg_right (by positivity)
    refine of_sum F sum hC ?_
    intro i t _ v hv
    rcases h i with he | ⟨r, hr, hi, ho⟩
    · simp only [F, he, mul_zero, zero_apply, map_zero]
    have hin : F i * A.P (Icc (a * r) (b * r ^ (5 / 3 : ℝ))) = F i := by
      have hi' := congrArg star hi
      rw [star_mul, (hE i).isSelfAdjoint.star_eq, (A.symm _ measurableSet_Icc).star_eq] at hi'
      exact (mul_assoc V (E i) _).trans (congrArg (V * ·) hi')
    exact sublevel_block (zero_le_one.trans hC) zero_le_one (mul_nonneg ha.le hr)
      (linear_ratio ha hb hr) hin ho v hv
  · have hC : 1 ≤ 1 + b / a ^ (5 / 3 : ℝ) := le_add_of_nonneg_right (by positivity)
    refine of_sum (fun i => (F i).adjoint) sumAdj hC ?_
    intro i t _ v hv
    rcases h i with he | ⟨r, hr, hi, ho⟩
    · rw [adj, he, zero_mul, zero_apply, map_zero]
    have hin : (F i).adjoint * A.P (Icc (a * r) (b * r)) = (F i).adjoint := by
      simpa only [F, ← star_eq_adjoint, star_mul, (A.symm _ measurableSet_Icc).star_eq]
        using congrArg star ho
    have hout : A.P (Icc (a * r) (b * r ^ (5 / 3 : ℝ))) * (F i).adjoint = (F i).adjoint := by
      rw [adj, ← mul_assoc, hi]
    have he : (0 : ℝ) ≤ 5 / 3 := by norm_num
    exact sublevel_block (zero_le_one.trans hC) he (mul_nonneg ha.le hr)
      (ratio ha hb hr he) hin hout v hv

end QG.Scalar.Integration.CutGrowth
