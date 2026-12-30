import QG.Scalar.Geometry.ForwardRates.RateBounds
import QG.Scalar.Geometry.Dirichlet.StrongProduct

/-! Multiplication by a strong potential on the unweighted rate space. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.Geometry QG.ScalarModel

set_option synthInstance.maxSize 2048

private def factor : ℝ := max supFactor (max 1 sobolevFactor * sobolevFactor)

private theorem factor_nonneg : 0 ≤ factor := supFactor_nonneg.trans (le_max_left _ _)

private theorem rateProduct_term (a b : List Axis) (h : a.length + b.length ≤ 2) (f g : Test) :
    ‖scalarL2 (multiplyTest (testDerivatives a f) (testDerivatives b g))‖ ≤
      factor * ‖includeScalar 2 f‖ * ‖includeRate g‖ := by
  by_cases ha : a.length ≤ 1
  · have hC := mul_nonneg supFactor_nonneg (norm_nonneg (includeScalar 2 f))
    refine (testProduct_l2 _ _ hC (testDerivative_sup a ha f)).trans ?_
    have hg : ‖scalarL2 (testDerivatives b g)‖ ≤ ‖includeRate g‖ := by
      rw [← rateDerivativeL2_test b (by omega)]
      exact rateDerivativeL2_bound _ _ _
    refine (mul_le_mul_of_nonneg_left hg hC).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) (norm_nonneg _)
  · let : ENNReal.HolderTriple 3 6 2 := by
      have hr : Real.HolderTriple 3 6 2 := by rw [Real.holderTriple_iff]; norm_num
      simpa using hr.ennrealOfReal
    have hB := spatial_lpNorm_mul (r := 2) ((testDerivatives a f).memLp 3 volume)
      ((testDerivatives b g).memLp 6 volume)
    have hA := testDerivative_l3_bound a (by omega) (by omega) f
    have hG := rateTest_l6 b (by omega) g
    change ‖(multiplyTest _ _).toLp 2 volume‖ ≤ _
    rw [SchwartzMap.norm_toLp]
    refine hB.trans ((mul_le_mul hA hG lpNorm_nonneg (lpNorm_nonneg.trans hA)).trans ?_)
    calc
      _ = max 1 sobolevFactor * sobolevFactor * ‖includeScalar 2 f‖ * ‖includeRate g‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (norm_nonneg _)

private theorem derivative_bound (a : List Axis) (ha : a.length ≤ 2) (f g : Test) :
    ‖scalarL2 (testDerivatives a (multiplyTest f g))‖ ≤
      4 * factor * ‖includeScalar 2 f‖ * ‖includeRate g‖ := by
  let L := productLists a
  let B := factor * ‖includeScalar 2 f‖ * ‖includeRate g‖
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg factor_nonneg (norm_nonneg _)) (norm_nonneg _)
  rw [ordered_product_expansion, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin L.length, B := by
      apply Finset.sum_le_sum
      intro j _
      have hm : L[j] ∈ productLists a := List.getElem_mem j.isLt
      exact rateProduct_term _ _ ((productLists_spec hm).2.2.trans_le ha) f g
    _ = (L.length : ℝ) * B := by simp [nsmul_eq_mul]
    _ ≤ 4 * B := by
      apply mul_le_mul_of_nonneg_right _ hB
      simp only [L, productLists_length, Nat.cast_pow, Nat.cast_ofNat]
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ha).trans_eq (by norm_num)
    _ = _ := by dsimp only [B]; ring

private theorem rateMul_exists : ∃ B : ScalarCompletion 2 →L[ℝ] Rate →L[ℝ] Rate,
    ∀ f g, B (includeScalar 2 f) (includeRate g) = includeRate (multiplyTest f g) := by
  let N : ℝ := Fintype.card (Orders 2)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hC : 0 ≤ Real.sqrt N * (4 * factor) :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) factor_nonneg)
  refine extend_test_bilinear (includeScalar 2) includeRate (dense_scalar 2) dense_rate
    (multiplyTest.compr₂ includeRate.toLinearMap) hC fun f g => ?_
  let B := 4 * factor * ‖includeScalar 2 f‖ * ‖includeRate g‖
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) factor_nonneg)
    (norm_nonneg _)) (norm_nonneg _)
  change ‖rateJets (multiplyTest f g)‖ ≤ _
  calc
    _ ≤ Real.sqrt N * B := by
      apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hB)
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt hN]
      calc
        _ ≤ ∑ _ : Orders 2, B ^ 2 := by
          exact Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _)
            (derivative_bound (List.ofFn a.2) (by simp; omega) f g) 2
        _ = N * B ^ 2 := by simp [N, nsmul_eq_mul]
    _ = _ := by dsimp only [B]; ring

def rateMul : ScalarCompletion 2 →L[ℝ] Rate →L[ℝ] Rate := rateMul_exists.choose

theorem rateMul_test (f g : Test) :
    rateMul (includeScalar 2 f) (includeRate g) = includeRate (multiplyTest f g) :=
  rateMul_exists.choose_spec f g

end QG.Scalar.Geometry.Dirichlet
