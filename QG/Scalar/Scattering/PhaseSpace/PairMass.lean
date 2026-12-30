import QG.Scalar.Scattering.PhaseSpace.Rest
import QG.Scalar.Scattering.SoftLimits.Packets.HardTest

/-! Internal masses and regularity of the ordered rest-frame pair. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

private theorem angle_norm_eq_one (u : Angle) : ‖u.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using u.property

private theorem opposite_leg_norm (m : ℝ) (hm : 0 < m) (u : Angle) (i : Fin 2) :
    ‖opposite m u.val i‖ = m / 2 := by
  fin_cases i
  · change ‖(m / 2) • u.val‖ = m / 2
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos hm]
  · change ‖(-m / 2) • u.val‖ = m / 2
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos hm]

/-- The absolute squared mass of each internal block is bounded below by the product of the two
angular fractions times the squared rest mass. -/
theorem opposite_internal (m : ℝ) (hm : 0 < m) (u v : Angle)
    (B : Finset (PairIndex 2 2)) (hB : B ∈ internal (PairIndex 2 2)) :
    let r := (1 - ⟪u.val, v.val⟫_ℝ) / 2
    m ^ 2 * (r * (1 - r)) ≤ |squareMass (signedLegs (opposite m u.val) (opposite m v.val)) B| := by
  classical
  let r := (1 - ⟪u.val, v.val⟫_ℝ) / 2
  change m ^ 2 * (r * (1 - r)) ≤ _
  have hcos : |⟪u.val, v.val⟫_ℝ| ≤ 1 := by
    simpa only [angle_norm_eq_one, mul_one] using abs_real_inner_le_norm u.val v.val
  have hr₀ : 0 ≤ r := by
    dsimp only [r]
    linarith only [(abs_le.mp hcos).2]
  have hr₁ : r ≤ 1 := by
    dsimp only [r]
    linarith only [(abs_le.mp hcos).1]
  have hleft : m ^ 2 * (r * (1 - r)) ≤ m ^ 2 * r :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr₀ (sub_le_self _ hr₀)) (sq_nonneg m)
  have hright : m ^ 2 * (r * (1 - r)) ≤ m ^ 2 * (1 - r) :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sub_nonneg.mpr hr₁) hr₁) (sq_nonneg m)
  have hfull : m ^ 2 * (r * (1 - r)) ≤ m ^ 2 :=
    hleft.trans (mul_le_of_le_one_right (sq_nonneg m) hr₁)
  have hcard : B.card = 2 := by
    have h := (Finset.mem_filter.mp hB).2
    simp only [PairIndex, Fintype.card_sum, Fintype.card_fin] at h
    omega
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hcard
  let S := squareMass (signedLegs (opposite m u.val) (opposite m v.val)) {i, j}
  have hmass : S = -(m ^ 2) ∨ S = m ^ 2 * r ∨ S = m ^ 2 * (1 - r) := by
    dsimp only [S]
    rw [squareMass, Finset.sum_pair hij]
    rcases i with i | i <;> rcases j with j | j
    all_goals
      simp only [minkowski, Prod.fst_add, Prod.snd_add, signedLegs, Sum.elim_inl,
        Sum.elim_inr, Function.comp_apply, nullVec, Prod.fst_neg, Prod.snd_neg,
        opposite_leg_norm m hm]
      fin_cases i <;> fin_cases j <;> norm_num at hij
    all_goals
      simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
        real_inner_self_eq_norm_sq, opposite_leg_norm m hm]
      norm_num [opposite]
      simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm v.val u.val, angle_norm_eq_one, one_pow, r]
      ring_nf
      simp
  change m ^ 2 * (r * (1 - r)) ≤ |S|
  rcases hmass with hmass | hmass | hmass
  · rw [hmass, abs_neg, abs_of_nonneg (sq_nonneg m)]
    exact hfull
  · exact hleft.trans (hmass ▸ le_abs_self S)
  · exact hright.trans (hmass ▸ le_abs_self S)

/-- A rest-frame pair with positive angular product is in the regular tree region. -/
theorem opposite_regular (m : ℝ) (hm : 0 < m) (u v : Angle)
    (hd : let r := (1 - ⟪u.val, v.val⟫_ℝ) / 2; 0 < r * (1 - r)) :
    (opposite m u.val, opposite m v.val) ∈ treeRegular 2 2 := by
  have hshell (w : Angle) : massShell (opposite m w.val) := by
    refine ⟨fun i => norm_pos_iff.mp ?_, ?_⟩
    · rw [opposite_leg_norm m hm]
      exact half_pos hm
    · rwa [opposite_total m hm w, invariantMass_rest m hm.le]
  refine ⟨hshell u, hshell v, fun B hB => abs_pos.mp ?_⟩
  exact (mul_pos (sq_pos_of_pos hm) hd).trans_le (opposite_internal m hm u v B hB)

end QG.Scalar.Scattering
