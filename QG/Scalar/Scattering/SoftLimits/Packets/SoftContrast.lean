import QG.Scalar.Scattering.SoftLimits.Packets.SoftReference

/-! The stationary soft tensor distinguishes nonparallel hard axes on the
plane transverse to the marked direction. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel
open QG.Scalar.Fields (transverse project_rank_one real_inner_sum)

theorem invariantMass_at_rest {m : ℝ} (hm : 0 < m) : invariantMass (m, 0) = m := by
  have hP : ‖(m, (0 : Space3)).2‖ < (m, (0 : Space3)).1 := by simpa using hm
  have hs := invariantMass_sq_of_future (m, 0) hP
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at hs
  exact (sq_eq_sq₀ (invariantMass_pos_of_future (m, 0) hP).le hm.le).mp hs

theorem boostTo_at_rest {m : ℝ} (hm : 0 < m) (q : Four) : boostTo (m, 0) q = q := by
  simp [boostTo, invariantMass_at_rest hm, hm.ne', mul_div_cancel_left₀]

private theorem transverse_perp_smul (l n : Space3) (s : ℝ)
    (h : ⟪l, n⟫_ℝ = 0) : transverse l (s • n) = s • n := by
  simp [transverse, real_inner_smul_right, h]

/-- For a ray perpendicular to the soft direction, the projected numerator
divided by soft energy is the ray magnitude times a fixed transverse tensor. -/
theorem Tsoft_perpendicular (l n : Space3) (s : ℝ) (hl : ‖l‖ = 1) (hn : ‖n‖ = 1)
    (h : ⟪l, n⟫_ℝ = 0) (i j : Axis) :
    Tsoft (nullVec (s • n)) l i j = |s| * (n i * n j - Project l i j / 2) := by
  have hl₀ : l ≠ 0 := by intro hz; simp [hz] at hl
  have hnl : ⟪n, l⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hnorm : ‖s • n‖ = |s| := by rw [norm_smul, hn, mul_one, Real.norm_eq_abs]
  by_cases hs : s = 0
  · subst s
    simp [Tsoft, nullVec]
  change (‖s • n‖ - ⟪s • n, l⟫_ℝ)⁻¹ *
      TTproject l (Matrix.of fun k b => (s • n) k * (s • n) b) i j = _
  rw [project_rank_one l (s • n) hl₀, transverse_perp_smul l n s h,
    real_inner_smul_left, hnl, mul_zero, sub_zero, hnorm]
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [show s * n i * (s * n j) = |s| ^ 2 * (n i * n j) by rw [sq_abs]; ring]
  field_simp [abs_ne_zero.mpr hs]

theorem softSum_perpendicular (c : Constants) {m : ℝ} (hm : 0 < m) (l n : Space3)
    (hl : ‖l‖ = 1) (hn : ‖n‖ = 1) (h : ⟪l, n⟫_ℝ = 0) (i j : Axis) :
    softSum c (m, 0) n l i j =
      (c.vertex * m / 2) * (n i * n j - Project l i j / 2) := by
  rw [softSum, invariantMass_at_rest hm, Fin.sum_univ_two]
  simp only [boostTo_at_rest hm, opposite, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Tsoft_perpendicular l n _ hl hn h, Tsoft_perpendicular l n _ hl hn h,
    abs_of_nonneg (by positivity : 0 ≤ m / 2), abs_of_nonpos (by linarith : -m / 2 ≤ 0)]
  ring

/-- The contraction of the difference with the incoming rank-one tensor is
strict in every noncollinear configuration on the transverse plane. -/
theorem softSum_contrast (c : Constants) {m : ℝ} (hm : 0 < m) (l n n' : Space3)
    (hl : ‖l‖ = 1) (hn : ‖n‖ = 1) (hn' : ‖n'‖ = 1)
    (h : ⟪l, n⟫_ℝ = 0) (h' : ⟪l, n'⟫_ℝ = 0) :
    ∑ i : Axis, ∑ j : Axis, n i * n j *
      (softSum c (m, 0) n l i j - softSum c (m, 0) n' l i j) =
      (c.vertex * m / 2) * (1 - ⟪n, n'⟫_ℝ ^ 2) := by
  have hentry (i j : Axis) :
      n i * n j * (softSum c (m, 0) n l i j - softSum c (m, 0) n' l i j) =
        (c.vertex * m / 2) * ((n i * n i) * (n j * n j) - (n i * n' i) * (n j * n' j)) := by
    rw [softSum_perpendicular c hm l n hl hn h, softSum_perpendicular c hm l n' hl hn' h']
    ring
  have htt : ∑ i : Axis, n i * n i = 1 := by
    rw [← real_inner_sum, real_inner_self_eq_norm_sq, hn, one_pow]
  simp_rw [hentry, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, htt, ← real_inner_sum, one_mul, pow_two]

theorem softSum_ne_of_perpendicular (c : Constants) {m : ℝ} (hm : 0 < m) (l n n' : Space3)
    (hl : ‖l‖ = 1) (hn : ‖n‖ = 1) (hn' : ‖n'‖ = 1)
    (h : ⟪l, n⟫_ℝ = 0) (h' : ⟪l, n'⟫_ℝ = 0) (hangle : |⟪n, n'⟫_ℝ| < 1) :
    softSum c (m, 0) n l ≠ softSum c (m, 0) n' l := by
  intro he
  have htest := softSum_contrast c hm l n n' hl hn hn' h h'
  simp only [he, sub_self, mul_zero, Finset.sum_const_zero] at htest
  have hpos : 0 < 1 - ⟪n, n'⟫_ℝ ^ 2 := by
    apply sub_pos.mpr
    have hs : ⟪n, n'⟫_ℝ ^ 2 < (1 : ℝ) ^ 2 := sq_lt_sq.mpr (by simpa using hangle)
    simpa only [one_pow] using hs
  exact (mul_pos (div_pos (mul_pos (vertex_pos c) hm) (by norm_num)) hpos).ne' htest.symm

end QG.Scalar.Scattering
