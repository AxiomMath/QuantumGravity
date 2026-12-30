import QG.Canonical.HardShift

/-! The canonical Rodrigues turn preserves the screen norm and takes
the incoming hard axis to the recoiling hard axis. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

private def hardShiftSkew (a b v : Space3) : Space3 :=
  ⟪a,v⟫_ℝ • b - ⟪b,v⟫_ℝ • a

private theorem hardShiftSkew_inner (a b u v : Space3) :
    ⟪u, hardShiftSkew a b v⟫_ℝ = -⟪hardShiftSkew a b u, v⟫_ℝ := by
  simp only [hardShiftSkew, inner_sub_right, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm u b, real_inner_comm u a]
  ring

private theorem hardShiftSkew_apply_skew (a b v : Space3) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    hardShiftSkew a b (hardShiftSkew a b (hardShiftSkew a b v)) =
      -(1 - ⟪a,b⟫_ℝ^2) • hardShiftSkew a b v := by
  have h₁ : ⟪a,a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have h₂ : ⟪b,b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  simp only [hardShiftSkew, inner_sub_right, real_inner_smul_right, h₁, h₂,
    real_inner_comm b a, smul_sub, smul_smul]
  module

private theorem hardShiftSkew_ortho (a b v : Space3) : ⟪v, hardShiftSkew a b v⟫_ℝ = 0 := by
  simp only [hardShiftSkew, inner_sub_right, real_inner_smul_right,
    real_inner_comm v a, real_inner_comm v b]
  ring

theorem hardShift_turn_norm (a b v : Space3) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : 1 + ⟪a,b⟫_ℝ ≠ 0) : ‖turn a b v‖ = ‖v‖ := by
  let S := hardShiftSkew a b
  let c := ⟪a,b⟫_ℝ
  let t := (1+c)⁻¹
  have hS : ⟪v,S (S v)⟫_ℝ = -‖S v‖^2 := by
    rw [hardShiftSkew_inner, real_inner_self_eq_norm_sq]
  have hS₂ : ‖S (S v)‖^2 = (1-c^2) * ‖S v‖^2 := by
    have h := hardShiftSkew_inner a b (S v) (S (S v))
    change ⟪S v, S (S (S v))⟫_ℝ = -⟪S (S v), S (S v)⟫_ℝ at h
    have hcube : S (S (S v)) = -(1-c^2) • S v := hardShiftSkew_apply_skew a b v ha hb
    rw [hcube, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at h
    change -(1-c^2) * ‖S v‖^2 = -‖S (S v)‖^2 at h
    linarith
  have ht : 1 - 2*t + t^2 * (1-c^2) = 0 := by
    have hc : 1 + c ≠ 0 := hab
    dsimp only [t]
    field_simp
    ring
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖v + S v + t • S (S v)‖^2 = ‖v‖^2
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, real_inner_smul_right,
    real_inner_smul_right, hardShiftSkew_ortho a b v, hardShiftSkew_ortho a b (S v),
    hS, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hS₂]
  linear_combination ‖S v‖^2 * ht

theorem hardShift_turn_axis (a b : Space3) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : 1 + ⟪a,b⟫_ℝ ≠ 0) : turn a b a = b := by
  have h₁ : ⟪a,a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have h₂ : ⟪b,b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  change a + hardShiftSkew a b a + (1+⟪a,b⟫_ℝ)⁻¹ •
    hardShiftSkew a b (hardShiftSkew a b a) = b
  have hS : hardShiftSkew a b (hardShiftSkew a b a) = -(1 - ⟪a,b⟫_ℝ^2) • a := by
    simp only [hardShiftSkew, inner_sub_right, real_inner_smul_right, h₁, h₂,
      real_inner_comm b a]
    module
  rw [hS]
  have hc : (1+⟪a,b⟫_ℝ)⁻¹ * -(1-⟪a,b⟫_ℝ^2) = ⟪a,b⟫_ℝ - 1 := by
    field_simp
    ring
  rw [smul_smul, hc]
  simp only [hardShiftSkew, h₁, one_smul, real_inner_comm b a]
  module

end QG.Scalar.Scattering
