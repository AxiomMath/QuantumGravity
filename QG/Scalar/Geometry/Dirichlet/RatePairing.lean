import QG.Scalar.Geometry.ForwardRates.RateBounds
import QG.Scalar.Geometry.Dirichlet.StrongProduct
import QG.Scalar.Geometry.Dirichlet.DenseProducts

/-! The value-value rate product paired against a strong scalar test. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.Geometry QG.ScalarModel QG.Approximation

set_option synthInstance.maxSize 2048

private def testValuePairFactor : ℝ := max 1 sobolevFactor * sobolevFactor

private theorem sobolevFactor_nonneg : 0 ≤ sobolevFactor :=
  mul_nonneg (by norm_num) compactSobolevConstant_nonneg

private theorem testValuePairFactor_nonneg : 0 ≤ testValuePairFactor :=
  mul_nonneg (zero_le_one.trans (le_max_left _ _)) sobolevFactor_nonneg

private theorem testTerm_bound_left (g h f : Test) (a b c : List Axis)
    (ha : a.length ≤ 2) (hb : b.length ≤ 1) (hc : c.length ≤ 2) :
    ‖⟪scalarL2 (multiplyTest (testDerivatives b g) (testDerivatives c h)),
      scalarL2 (testDerivatives a f)⟫_ℝ‖ ≤
      testValuePairFactor * ‖includeRate g‖ * ‖includeRate h‖ * ‖includeScalar 2 f‖ := by
  let F := testDerivatives a f
  let G := testDerivatives b g
  let H := testDerivatives c h
  change ‖⟪(multiplyTest G H).toLp 2 volume, F.toLp 2 volume⟫_ℝ‖ ≤ _
  rw [Real.norm_eq_abs, inner_test]
  have he : (fun x => multiplyTest G H x * F x) = (⇑G * ⇑F * ⇑H : Function3) := by
    funext x
    simp only [multiplyTest_apply, Pi.mul_apply]
    ring
  rw [he]
  have hG := rateTest_l3 b hb g
  have hF := testDerivative_l6_bound a ha f
  have hH := rateTest_l2 c hc h
  have hR : 0 ≤ max 1 sobolevFactor * ‖includeRate g‖ :=
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) (norm_nonneg _)
  have hS : 0 ≤ sobolevFactor * ‖includeScalar 2 f‖ :=
    mul_nonneg sobolevFactor_nonneg (norm_nonneg _)
  calc
    _ ≤ lpNorm G 3 volume * lpNorm F 6 volume * lpNorm H 2 volume :=
      (spatial_holder_val_grad (G.memLp 3 volume) (F.memLp 6 volume) (H.memLp 2 volume)).2
    _ ≤ (max 1 sobolevFactor * ‖includeRate g‖) *
        (sobolevFactor * ‖includeScalar 2 f‖) * ‖includeRate h‖ :=
      mul_le_mul (mul_le_mul hG hF lpNorm_nonneg hR) hH lpNorm_nonneg (mul_nonneg hR hS)
    _ = _ := by unfold testValuePairFactor; ring

private theorem testTerm_bound (g h f : Test) (a b c : List Axis)
    (ha : a.length ≤ 2) (hbc : b.length + c.length = a.length) :
    ‖⟪scalarL2 (multiplyTest (testDerivatives b g) (testDerivatives c h)),
      scalarL2 (testDerivatives a f)⟫_ℝ‖ ≤
      testValuePairFactor * ‖includeRate g‖ * ‖includeRate h‖ * ‖includeScalar 2 f‖ := by
  by_cases hb : b.length ≤ 1
  · exact testTerm_bound_left g h f a b c ha hb (by omega)
  · have hs : multiplyTest (testDerivatives b g) (testDerivatives c h) =
        multiplyTest (testDerivatives c h) (testDerivatives b g) := by
      ext x
      exact mul_comm _ _
    rw [hs]
    refine (testTerm_bound_left h g f a c b ha (by omega) (by omega)).trans_eq ?_
    ring

private theorem testOrder_bound (g h f : Test) (a : List Axis) (ha : a.length ≤ 2) :
    ‖⟪scalarL2 (testDerivatives a (multiplyTest g h)), scalarL2 (testDerivatives a f)⟫_ℝ‖ ≤
      4 * (testValuePairFactor * ‖includeRate g‖ * ‖includeRate h‖ * ‖includeScalar 2 f‖) := by
  let l := productLists a
  let T (j : Fin l.length) :=
    ⟪scalarL2 (multiplyTest (testDerivatives l[j].1 g) (testDerivatives l[j].2 h)),
      scalarL2 (testDerivatives a f)⟫_ℝ
  let D := testValuePairFactor * ‖includeRate g‖ * ‖includeRate h‖ * ‖includeScalar 2 f‖
  have hD : 0 ≤ D :=
    mul_nonneg (mul_nonneg (mul_nonneg testValuePairFactor_nonneg (norm_nonneg _))
      (norm_nonneg _)) (norm_nonneg _)
  have hT (j : Fin l.length) : ‖T j‖ ≤ D := by
    let p := l[j]
    have hm : p ∈ productLists a := List.getElem_mem j.isLt
    exact testTerm_bound g h f a p.1 p.2 ha (productLists_spec hm).2.2
  rw [ordered_product_expansion, map_sum, sum_inner]
  calc
    _ ≤ ∑ j : Fin l.length, ‖T j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin l.length, D := Finset.sum_le_sum fun j _ => hT j
    _ = (l.length : ℝ) * D := by simp [nsmul_eq_mul]
    _ ≤ 4 * D := by
      apply mul_le_mul_of_nonneg_right _ hD
      simp only [l, productLists_length, Nat.cast_pow, Nat.cast_ofNat]
      have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ha
      norm_num at h
      exact h

private def ellipticMap : Test →L[ℝ] Test :=
  ContinuousLinearMap.id ℝ Test - testLap + testLap ∘L testLap

private def testValuePairF (g h : Test) : Test →ₗ[ℝ] ℝ :=
  (innerₗ RealL2 (scalarL2 (multiplyTest g h))).comp (scalarL2 ∘L ellipticMap).toLinearMap

private theorem testValuePairF_apply (g h f : Test) :
    testValuePairF g h f = ⟪scalarL2 (multiplyTest g h), scalarL2 (ellipticTest f)⟫_ℝ := rfl

private def valuePairFactor : ℝ := (Fintype.card (Orders 2) : ℝ) * 4 * testValuePairFactor

private theorem valuePairFactor_nonneg : 0 ≤ valuePairFactor :=
  mul_nonneg (by positivity) testValuePairFactor_nonneg

private theorem testValuePairF_bound (g h f : Test) :
    ‖testValuePairF g h f‖ ≤ valuePairFactor * ‖includeRate g‖ * ‖includeRate h‖ *
      ‖includeScalar 2 f‖ := by
  rw [testValuePairF_apply, ← ellipticTest_pairing]
  calc
    _ ≤ ∑ a : Orders 2, ‖⟪scalarL2 (testDerivatives (List.ofFn a.2) (multiplyTest g h)),
        scalarL2 (testDerivatives (List.ofFn a.2) f)⟫_ℝ‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Orders 2, 4 *
        (testValuePairFactor * ‖includeRate g‖ * ‖includeRate h‖ * ‖includeScalar 2 f‖) :=
      Finset.sum_le_sum fun a _ => testOrder_bound g h f (List.ofFn a.2) (by
        simpa only [List.length_ofFn] using Nat.le_of_lt_succ a.1.isLt)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, valuePairFactor]; ring

private def valuePairF (g h : Test) : ScalarCompletion 2 →L[ℝ] ℝ :=
  (testValuePairF g h).extendOfNorm (includeScalar 2).toLinearMap

private theorem valuePairF_test (g h f : Test) :
    valuePairF g h (includeScalar 2 f) = testValuePairF g h f :=
  LinearMap.extendOfNorm_eq (dense_scalar 2)
    ⟨valuePairFactor * ‖includeRate g‖ * ‖includeRate h‖, testValuePairF_bound g h⟩ f

private theorem valuePairF_bound (g h : Test) :
    ‖valuePairF g h‖ ≤ valuePairFactor * ‖includeRate g‖ * ‖includeRate h‖ :=
  LinearMap.opNorm_extendOfNorm_le (dense_scalar 2)
    (mul_nonneg (mul_nonneg valuePairFactor_nonneg (norm_nonneg _)) (norm_nonneg _))
    (testValuePairF_bound g h)

private theorem valuePairF_ext {A B : ScalarCompletion 2 →L[ℝ] ℝ}
    (h : ∀ f : Test, A (includeScalar 2 f) = B (includeScalar 2 f)) :
    A = B :=
  DFunLike.coe_injective ((dense_scalar 2).equalizer A.continuous B.continuous (funext h))

private def valuePairOnTests : Test →ₗ[ℝ] Test →ₗ[ℝ] ScalarCompletion 2 →L[ℝ] ℝ :=
  LinearMap.mk₂ ℝ valuePairF
    (fun g g' h => valuePairF_ext fun f => by
      simp only [add_apply, valuePairF_test, testValuePairF_apply, map_add, LinearMap.add_apply,
        inner_add_left])
    (fun c g h => valuePairF_ext fun f => by
      simp only [smul_apply, valuePairF_test, testValuePairF_apply, map_smul, LinearMap.smul_apply,
        real_inner_smul_left, smul_eq_mul])
    (fun g h h' => valuePairF_ext fun f => by
      simp only [add_apply, valuePairF_test, testValuePairF_apply, map_add, inner_add_left])
    (fun c g h => valuePairF_ext fun f => by
      simp only [smul_apply, valuePairF_test, testValuePairF_apply, map_smul, real_inner_smul_left,
        smul_eq_mul])

private theorem exists_valuePair :
    ∃ L : Rate →L[ℝ] Rate →L[ℝ] ScalarCompletion 2 →L[ℝ] ℝ,
      ∀ g h : Test, L (includeRate g) (includeRate h) = valuePairF g h := by
  obtain ⟨L, hL⟩ := extend_test_bilinear (X := Rate) (Y := Rate) (Z := ScalarCompletion 2 →L[ℝ] ℝ)
    includeRate includeRate dense_rate dense_rate valuePairOnTests valuePairFactor_nonneg (fun g h =>
      show ‖valuePairF g h‖ ≤ valuePairFactor * ‖includeRate g‖ * ‖includeRate h‖ from
        valuePairF_bound g h)
  exact ⟨L, hL⟩

/-- The product of two rates paired weakly against an order-two strong Dirichlet scalar. -/
def valuePair : Rate →L[ℝ] Rate →L[ℝ] ScalarCompletion 2 →L[ℝ] ℝ :=
  Classical.choose exists_valuePair

private theorem valuePair_schwartz (g h f : Test) :
    valuePair (includeRate g) (includeRate h) (includeScalar 2 f) =
      ⟪scalarL2 (multiplyTest g h), scalarL2 (ellipticTest f)⟫_ℝ := by
  have he := Classical.choose_spec exists_valuePair g h
  change valuePair (includeRate g) (includeRate h) = valuePairF g h at he
  rw [he, valuePairF_test, testValuePairF_apply]

private def ellipticMultiplier (f : Test) : RealL2 →L[ℝ] RealL2 :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL volume ∞ 2 2 ((ellipticTest f).toLp ∞ volume)

private theorem ellipticMultiplier_ae (f : Test) (v : RealL2) :
    ⇑(ellipticMultiplier f v) =ᵐ[volume] fun x => ellipticTest f x * v x := by
  refine ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
    ((ellipticTest f).toLp ∞ volume) v).trans ?_
  exact ((ellipticTest f).coeFn_toLp ∞ volume).mono fun x hx => by
    simp only [ContinuousLinearMap.mul_apply', hx]

private theorem rateValue_inner (u v : Rate) (f : Test) :
    ⟪rateDerivativeL2 [] (by simp) u, ellipticMultiplier f (rateDerivativeL2 [] (by simp) v)⟫_ℝ =
      ∫ x, rateDerivativeL2 [] (by simp) u x * rateDerivativeL2 [] (by simp) v x * ellipticTest f x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ellipticMultiplier_ae f (rateDerivativeL2 [] (by simp) v)] with x hx
  rw [hx, Real.inner_apply]
  ring

theorem valuePair_test (u v : Rate) (f : Test) :
    valuePair u v (includeScalar 2 f) =
      ∫ x, rateDerivativeL2 [] (by simp) u x * rateDerivativeL2 [] (by simp) v x * ellipticTest f x := by
  rw [← rateValue_inner]
  refine dense_rate.induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro g
  refine dense_rate.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro h
  rw [valuePair_schwartz, rateValue_inner]
  change ⟪(multiplyTest g h).toLp 2 volume, (ellipticTest f).toLp 2 volume⟫_ℝ = _
  rw [inner_test]
  apply integral_congr_ae
  filter_upwards [rateDerivativeL2_test_ae [] (by simp) g,
    rateDerivativeL2_test_ae [] (by simp) h] with x hg hh
  rw [hg, hh]
  rfl

end QG.Scalar.Geometry.Dirichlet
