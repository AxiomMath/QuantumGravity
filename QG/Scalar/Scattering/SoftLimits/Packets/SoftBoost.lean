import QG.Scalar.Scattering.PhaseSpace.Rest

/-! Control of the nominal momenta in the reference marked kernel. -/

noncomputable section
open scoped InnerProductSpace Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel

theorem invariantMass_sq_of_future (P : Four) (hP : ‖P.2‖ < P.1) :
    invariantMass P ^ 2 = P.1 ^ 2 - ‖P.2‖ ^ 2 := by
  unfold invariantMass
  rw [minkowski, real_inner_self_eq_norm_sq, Real.sq_sqrt]
  · ring
  · nlinarith [norm_nonneg P.2]

theorem invariantMass_pos_of_future (P : Four) (hP : ‖P.2‖ < P.1) :
    0 < invariantMass P := by
  unfold invariantMass
  apply Real.sqrt_pos.mpr
  rw [minkowski, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg P.2]

private theorem boost_scalar_identity (E m u s : ℝ) (hm : m ≠ 0) (hEm : E + m ≠ 0) :
    let a := (u + s / (E + m)) / m
    ((E * u + s) / m)^2 - u^2 = 2 * a * s + a^2 * (E^2 - m^2) := by
  dsimp only
  field_simp
  ring

theorem boostTo_preserves_square (P : Four) (hP : ‖P.2‖ < P.1) (q : Four) :
    minkowski (boostTo P q) (boostTo P q) = minkowski q q := by
  let m := invariantMass P
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have hE : 0 < P.1 := (norm_nonneg _).trans_lt hP
  let b := ⟪P.2, q.2⟫_ℝ
  let a := (q.1 + b / (P.1 + m)) / m
  have hm₂ : ‖P.2‖ ^ 2 = P.1 ^ 2 - m ^ 2 := by
    linarith [invariantMass_sq_of_future P hP]
  change -((P.1 * q.1 + b) / m) * ((P.1 * q.1 + b) / m) +
    ⟪q.2 + a • P.2, q.2 + a • P.2⟫_ℝ = -q.1 * q.1 + ⟪q.2, q.2⟫_ℝ
  rw [real_inner_self_eq_norm_sq, norm_add_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hm₂,
    show ⟪q.2, P.2⟫_ℝ = b from real_inner_comm _ _,
    real_inner_self_eq_norm_sq]
  have h := boost_scalar_identity P.1 m q.1 b hm.ne' (add_pos hE hm).ne'
  dsimp only at h
  change ((P.1 * q.1 + b) / m)^2 - q.1^2 = 2 * a * b + a^2 * (P.1^2 - m^2) at h
  change -((P.1 * q.1 + b) / m) * ((P.1 * q.1 + b) / m) +
    (‖q.2‖^2 + 2 * (a * b) + a^2 * (P.1^2 - m^2)) = -q.1 * q.1 + ‖q.2‖^2
  linarith only [h]

theorem boostTo_null_energy (P : Four) (hP : ‖P.2‖ < P.1) (k : Space3) :
    (boostTo P (nullVec k)).1 = ‖(boostTo P (nullVec k)).2‖ := by
  let w := boostTo P (nullVec k)
  have hm := invariantMass_pos_of_future P hP
  have hw : 0 ≤ w.1 := by
    change 0 ≤ (P.1 * ‖k‖ + ⟪P.2, k⟫_ℝ) / invariantMass P
    apply div_nonneg _ hm.le
    have h := neg_le_of_abs_le (abs_real_inner_le_norm P.2 k)
    have h' := mul_le_mul_of_nonneg_right hP.le (norm_nonneg k)
    linarith
  have h := boostTo_preserves_square P hP (nullVec k)
  have hn : minkowski (nullVec k) (nullVec k) = 0 := by
    simp only [minkowski, nullVec, real_inner_self_eq_norm_sq]
    ring
  rw [hn] at h
  change minkowski w w = 0 at h
  rw [minkowski, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ hw (norm_nonneg _)).mp (by linarith)

theorem boostTo_opposite_energy (P : Four) (hP : ‖P.2‖ < P.1) (n : Space3) :
    (∑ i, (boostTo P (nullVec (opposite (invariantMass P) n i))).1) = P.1 * ‖n‖ := by
  let m := invariantMass P
  let q := opposite m n
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have h₀ : ∑ i, ‖q i‖ = m * ‖n‖ := by
    simp only [q, opposite, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, norm_smul,
      Real.norm_eq_abs, abs_of_pos (half_pos hm), abs_of_neg (by linarith : -m / 2 < 0)]
    ring
  have h₁ : ∑ i, q i = 0 := by
    simp [q, opposite, Fin.sum_univ_two, neg_div, neg_smul]
  change ∑ i, (P.1 * ‖q i‖ + ⟪P.2, q i⟫_ℝ) / m = P.1 * ‖n‖
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum,
    h₀, h₁, inner_zero_right, add_zero]
  field_simp

end QG.Scalar.Scattering
