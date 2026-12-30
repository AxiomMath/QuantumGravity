import QG.Scalar.Fields.Returns.Gap.RareReturnBareSymbol

/-! Contraction of the screened scalar numerator in the physical shear pair. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson
open private legScale legScale_eq constantScale from QG.Boson.WhiteSymbol.Scaling

private def tensorTest (v : Fibre) (a b : Space3) : ℂ :=
  ∑ i, ∑ j, v (tt i j) * (a i * b j : ℝ)

private theorem tensorTest_zero_left (k b : Space3) {v : Fibre} (h : Screen k v) :
    tensorTest v k b = 0 := by
  rw [tensorTest, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  simp only [Complex.ofReal_mul, ← mul_assoc, ← Finset.sum_mul]
  have hj : (∑ i, v (tt i j) * (k i : ℂ)) = 0 := by
    simpa only [mul_comm] using h.2.2 j
  rw [hj, zero_mul]

private theorem tensorTest_comm {k : Space3} {v : Fibre} (h : Screen k v) (a b : Space3) :
    tensorTest v a b = tensorTest v b a := by
  rw [tensorTest, tensorTest, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [h.1 j i, mul_comm (a j)]

private theorem tensorTest_sub_smul_left (a k b : Space3) (t : ℝ) (v : Fibre) :
    tensorTest v (a - t • k) b = tensorTest v a b - (t : ℂ) * tensorTest v k b := by
  simp only [tensorTest, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_sub,
    Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem screen_project_trace (k : Space3) {v : Fibre} (h : Screen k v) :
    (∑ i, ∑ j, v (tt i j) * (Project k i j : ℂ)) = 0 := by
  have he (i j : Axis) : v (tt i j) * (Project k i j : ℂ) =
      (if i = j then v (tt i i) else 0) -
        ((‖k‖ ^ 2 : ℝ) : ℂ)⁻¹ * (v (tt i j) * (k i * k j : ℝ)) := by
    by_cases h : i = j
    · subst j
      simp [Project, kr, div_eq_mul_inv]
      ring
    · simp [Project, kr, h, div_eq_mul_inv]
      ring
  simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  change (∑ i, v (tt i i)) - ((‖k‖ ^ 2 : ℝ) : ℂ)⁻¹ * tensorTest v k k = 0
  rw [h.2.1, tensorTest_zero_left k k h, mul_zero, sub_zero]

/-- In Lebesgue momentum coordinates the rank-one TT projection can be
inserted exactly in the contraction against a screened tensor leg. -/
theorem rareReturn_screened_rankOne (k l : Space3) (hk : k ≠ 0) {v : Fibre}
    (h : Screen k v) :
    (∑ i, ∑ j, v (tt i j) * (TTproject k (Matrix.of fun a b => l a * l b) i j : ℂ)) =
      ∑ i, ∑ j, v (tt i j) * (l i * l j : ℝ) := by
  let r := transverse k l
  simp_rw [project_rank_one k l hk, Complex.ofReal_sub, Complex.ofReal_mul,
    mul_sub, Finset.sum_sub_distrib]
  have hnorm : (∑ i, ∑ j, v (tt i j) * ((‖r‖ ^ 2 / 2 : ℝ) : ℂ) * (Project k i j : ℂ)) = 0 := by
    have hm (i j : Axis) : v (tt i j) * ((‖r‖ ^ 2 / 2 : ℝ) : ℂ) * (Project k i j : ℂ) =
        ((‖r‖ ^ 2 / 2 : ℝ) : ℂ) * (v (tt i j) * (Project k i j : ℂ)) := by ring
    simp_rw [hm, ← Finset.mul_sum, screen_project_trace k h, mul_zero]
  have htrace : (∑ i, ∑ j, v (tt i j) * (((‖r‖ ^ 2 / 2 : ℝ) : ℂ) * (Project k i j : ℂ))) = 0 := by
    simpa only [mul_assoc] using hnorm
  rw [htrace, sub_zero]
  have ht (a : Space3) : tensorTest v r a = tensorTest v l a := by
    rw [show r = transverse k l from rfl, transverse, tensorTest_sub_smul_left, tensorTest_zero_left k a h, mul_zero, sub_zero]
  have htensor : tensorTest v r r = tensorTest v l l := by
    rw [ht, tensorTest_comm h l r, ht]
  simpa only [tensorTest, Complex.ofReal_mul] using htensor

/-- Dividing the three white residues by the product of frequencies and
by Planck's constant gives the scalar prefactor of the ordered pair. -/
theorem rareReturn_white_pair_prefactor (c : Constants) (k : Shell 3) :
    (2 * Real.pi) ^ (-3/2 : ℝ) * legScale c k / (∏ i, ‖k i‖) / c.hbar =
      Real.sqrt c.hbar / (2 ^ (3/2 : ℝ) * (2 * Real.pi) ^ (3/2 : ℝ) *
        Real.sqrt (∏ i, ‖k i‖)) := by
  let P := ∏ i, ‖k i‖
  have hP : 0 ≤ P := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have h := c.quantum
  by_cases hp : P = 0
  · rw [legScale_eq, show (∏ i, ‖k i‖) = 0 from hp]
    simp
  have hPs : 0 < Real.sqrt P := Real.sqrt_pos.mpr (lt_of_le_of_ne hP (Ne.symm hp))
  rw [legScale_eq]
  change _ * (constantScale c * Real.sqrt P) / P / c.hbar = _ / (_ * _ * Real.sqrt P)
  have htwo : (2 : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt 2 ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hscale : constantScale c * Real.sqrt 2 ^ 3 = c.hbar * Real.sqrt c.hbar := by
    rw [constantScale, Real.sqrt_div h.le, div_pow, div_mul_cancel₀ _
      (pow_ne_zero _ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne')]
    rw [pow_succ, Real.sq_sqrt h.le]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpiPow : 0 < (2 * Real.pi) ^ (3/2 : ℝ) := Real.rpow_pos_of_pos hpi _
  rw [show (-3/2 : ℝ) = -(3/2) by ring, Real.rpow_neg hpi.le, htwo]
  field_simp [h.ne', hp, hPs.ne', hpiPow.ne', Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  linear_combination (Real.sqrt P)^2 * hscale + c.hbar * Real.sqrt c.hbar * (Real.sq_sqrt hP)

end QG.Scalar.Fields
