import QG.ScalarModel.LabFrame
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Shape cutoff and the ordered Gram–Schmidt axes of the installed triangle. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory.LabTriangle

open QG.ScalarModel QG.ScalarModel.Lab

/-- Cut off degenerate and large shapes, retaining the installed unit right triangle. -/
def cutoff (t : Fin 3 → ℝ) : ℝ :=
  Real.smoothTransition (4 * determinant t - 1) * Real.smoothTransition (4 - (t 0 + t 1))

theorem cutoff_smooth (n : ℕ) : ContDiff ℝ n cutoff := by
  have hdet : ContDiff ℝ n determinant := by unfold determinant; fun_prop
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul hdet |>.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem cutoff_mem (t : Fin 3 → ℝ) : cutoff t ∈ Icc 0 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _)⟩

theorem cutoff_zero (t : Fin 3 → ℝ) (h : determinant t ≤ 1/4 ∨ 4 ≤ t 0 + t 1) :
    cutoff t = 0 := by
  rcases h with hdet | htr
  · rw [cutoff, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [cutoff, Real.smoothTransition.zero_of_nonpos (x := 4 - _) (by linarith), mul_zero]

theorem cutoff_one_near : ∀ᶠ t in 𝓝 (![1, 1, 0] : Fin 3 → ℝ), cutoff t = 1 := by
  have hd : Continuous determinant := by unfold determinant; fun_prop
  have ht : Continuous (fun t : Fin 3 → ℝ => t 0 + t 1) := by fun_prop
  have hdn : ∀ᶠ t in 𝓝 (![1,1,0] : Fin 3 → ℝ), 1/2 < determinant t :=
    hd.continuousAt.eventually (eventually_gt_nhds (by norm_num [determinant]))
  have htn : ∀ᶠ t in 𝓝 (![1,1,0] : Fin 3 → ℝ), t 0 + t 1 < 3 :=
    ht.continuousAt.eventually (eventually_lt_nhds (by norm_num))
  filter_upwards [hdn, htn] with t hd ht
  rw [cutoff, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * determinant t - 1 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 4 - (t 0 + t 1) by linarith), one_mul]

def first (X : Forty) : Space3 := ‖edge X false‖⁻¹ • edge X false

def residual (X : Forty) : Space3 := edge X true - ⟪first X, edge X true⟫_ℝ • first X

def second (X : Forty) : Space3 := ‖residual X‖⁻¹ • residual X

theorem first_leg_ne_zero {X : Forty} (h : 0 < determinant (gram X)) : edge X false ≠ 0 := by
  intro hz
  simp [determinant, gram, hz] at h

theorem first_norm {X : Forty} (h : 0 < determinant (gram X)) : ‖first X‖ = 1 := by
  rw [first, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (first_leg_ne_zero h))]

private theorem first_inner_residual {X : Forty} (h : 0 < determinant (gram X)) :
    ⟪first X, residual X⟫_ℝ = 0 := by
  rw [residual, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, first_norm h]
  ring

theorem gram_det_eq {X : Forty} (h : 0 < determinant (gram X)) :
    determinant (gram X) = ‖edge X false‖ ^ 2 * ‖residual X‖ ^ 2 := by
  have hnorm : ‖residual X‖ ^ 2 = ‖edge X true‖ ^ 2 - ⟪first X, edge X true⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, residual, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm (edge X true) (first X),
      real_inner_self_eq_norm_sq, first_norm h]
    ring
  have hscale : ‖edge X false‖ * ⟪first X, edge X true⟫_ℝ = ⟪edge X false, edge X true⟫_ℝ := by
    rw [first, real_inner_smul_left, ← mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (first_leg_ne_zero h)), one_mul]
  change ‖edge X false‖ ^ 2 * ‖edge X true‖ ^ 2 - ⟪edge X false,edge X true⟫_ℝ ^ 2 = _
  rw [hnorm, ← hscale]
  ring

theorem residual_ne_zero {X : Forty} (h : 0 < determinant (gram X)) : residual X ≠ 0 := by
  intro hz
  rw [gram_det_eq h, hz] at h
  simp at h

theorem second_norm {X : Forty} (h : 0 < determinant (gram X)) : ‖second X‖ = 1 := by
  rw [second, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (residual_ne_zero h))]

theorem first_inner_second {X : Forty} (h : 0 < determinant (gram X)) :
    ⟪first X, second X⟫_ℝ = 0 := by
  rw [second, real_inner_smul_right, first_inner_residual h, mul_zero]

theorem edge_continuous (b : Bool) : Continuous (fun X : Forty => edge X b) :=
  (continuous_apply (if b then 2 else 1)).sub (continuous_apply 0)

theorem gram_continuous : Continuous gram := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (edge_continuous false).norm.pow 2
  · exact (edge_continuous true).norm.pow 2
  · exact (edge_continuous false).inner (edge_continuous true)

/-- The full open domain on which the pose is fixed by the actual labelled edges. -/
def good : Set Forty := {X | 0 < determinant (gram X)}

theorem good_open : IsOpen good := by
  have h : Continuous determinant := by unfold determinant; fun_prop
  exact isOpen_lt continuous_const (h.comp gram_continuous)

theorem first_continuousOn : ContinuousOn first good :=
  (((edge_continuous false).continuousOn.norm.inv₀ fun _ h =>
    norm_ne_zero_iff.mpr (first_leg_ne_zero h))).smul (edge_continuous false).continuousOn

theorem residual_continuousOn : ContinuousOn residual good :=
  (edge_continuous true).continuousOn.sub
    ((first_continuousOn.inner (𝕜 := ℝ) (edge_continuous true).continuousOn).smul first_continuousOn)

theorem second_continuousOn : ContinuousOn second good :=
  ((residual_continuousOn.norm.inv₀ fun _ h => norm_ne_zero_iff.mpr (residual_ne_zero h))).smul
    residual_continuousOn

end QG.Scalar.Laboratory.LabTriangle
