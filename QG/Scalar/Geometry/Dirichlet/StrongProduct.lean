import QG.Scalar.Geometry.Dirichlet.StrongSlot
import QG.Scalar.Geometry.Dirichlet.DenseProducts

/-! Multiplication on the strong scalar Dirichlet completion. -/

noncomputable section
open MeasureTheory
open scoped BoundedContinuousFunction

namespace QG.Scalar.Geometry.Dirichlet

open QG.Geometry QG.ScalarModel

set_option synthInstance.maxSize 2048

def supFactor : ℝ :=
  ‖scalarDerivativeBCF [] (by simp)‖ + ∑ i : Axis, ‖scalarDerivativeBCF [i] (by simp)‖

theorem supFactor_nonneg : 0 ≤ supFactor :=
  add_nonneg (norm_nonneg (scalarDerivativeBCF [] (by simp)))
    (Finset.sum_nonneg fun i _ => norm_nonneg (scalarDerivativeBCF [i] (by simp)))

private theorem bcfOpNorm_le (a : List Axis) (ha : a.length ≤ 1) :
    ‖scalarDerivativeBCF a ha‖ ≤ supFactor := by
  unfold supFactor
  cases a with
  | nil =>
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => norm_nonneg (scalarDerivativeBCF [i] (by simp)))
  | cons i a =>
    have h : a = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [List.length_cons] at ha
      omega
    subst a
    exact (Finset.single_le_sum (fun j _ => norm_nonneg (scalarDerivativeBCF [j] (by simp)))
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left (norm_nonneg (scalarDerivativeBCF [] (by simp))))

theorem testDerivative_sup (a : List Axis) (ha : a.length ≤ 1) (f : Test) (x : Space3) :
    ‖testDerivatives a f x‖ ≤ supFactor * ‖includeScalar 2 f‖ := by
  rw [congrFun (testDerivatives_apply a f) x, ← congrFun (scalarDerivativeBCF_test a ha f) x]
  exact ((scalarDerivativeBCF a ha (includeScalar 2 f)).norm_coe_le_norm x).trans
    (((scalarDerivativeBCF a ha).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (bcfOpNorm_le a ha) (norm_nonneg _)))

private theorem testDerivative_l2 (a : List Axis) (ha : 0 < a.length) (h₃ : a.length ≤ 3)
    (f : Test) : ‖scalarL2 (testDerivatives a f)‖ ≤ ‖includeScalar 2 f‖ := by
  change ‖(testDerivatives a f).toLp 2 volume‖ ≤ _
  rw [← scalarDerivativeL2_test a ha h₃ f]
  exact scalarDerivativeL2_bound a ha h₃ _

theorem testProduct_l2 (f g : Test) {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ x, ‖f x‖ ≤ K) :
    ‖scalarL2 (multiplyTest f g)‖ ≤ K * ‖scalarL2 g‖ := by
  change ‖(multiplyTest f g).toLp 2 volume‖ ≤ K * ‖g.toLp 2 volume‖
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp]
  let G : Function3 := fun x => ‖g x‖
  have hm : MemLp (K • G) 2 volume := (g.memLp 2 volume).norm.const_smul K
  have h := lpNorm_mono_real (f := ⇑(multiplyTest f g)) hm fun x => by
    rw [multiplyTest_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (hf x) (norm_nonneg _)
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hK] at h
  exact h.trans_eq (congrArg (fun r => K * r) (lpNorm_norm g.continuous.aestronglyMeasurable 2))

private theorem productTerm_l2 (a b : List Axis) (h₀ : 0 < a.length + b.length)
    (h₃ : a.length + b.length ≤ 3) (f g : Test) :
    ‖scalarL2 (multiplyTest (testDerivatives a f) (testDerivatives b g))‖ ≤
      supFactor * ‖includeScalar 2 f‖ * ‖includeScalar 2 g‖ := by
  by_cases ha : a.length ≤ 1 ∧ 0 < b.length
  · have hC : 0 ≤ supFactor * ‖includeScalar 2 f‖ := mul_nonneg supFactor_nonneg (norm_nonneg _)
    exact (testProduct_l2 _ _ hC (testDerivative_sup a ha.1 f)).trans
      (mul_le_mul_of_nonneg_left (testDerivative_l2 b ha.2 (by omega) g) hC)
  · have ht : b.length ≤ 1 ∧ 0 < a.length := by omega
    have hC : 0 ≤ supFactor * ‖includeScalar 2 g‖ := mul_nonneg supFactor_nonneg (norm_nonneg _)
    have hswap : multiplyTest (testDerivatives a f) (testDerivatives b g) =
        multiplyTest (testDerivatives b g) (testDerivatives a f) := by
      ext x
      exact mul_comm _ _
    rw [hswap]
    calc
      _ ≤ (supFactor * ‖includeScalar 2 g‖) * ‖scalarL2 (testDerivatives a f)‖ :=
        testProduct_l2 _ _ hC (testDerivative_sup b ht.1 g)
      _ ≤ (supFactor * ‖includeScalar 2 g‖) * ‖includeScalar 2 f‖ :=
        mul_le_mul_of_nonneg_left (testDerivative_l2 a ht.2 (by omega) f) hC
      _ = _ := by ring

theorem ordered_product_expansion (f g : Test) (a : List Axis) :
    testDerivatives a (multiplyTest f g) =
      ∑ j : Fin (productLists a).length,
        multiplyTest (testDerivatives (productLists a)[j].1 f)
          (testDerivatives (productLists a)[j].2 g) := by
  ext x
  have he : (⇑(multiplyTest f g) : Function3) = fun y => f y * g y :=
    funext (multiplyTest_apply f g)
  simp only [testDerivatives_apply, he, spatial_product (fun m : ℕ => f.smooth m)
    (fun m : ℕ => g.smooth m), sum_map_eq_finset, sum_apply, multiplyTest_apply]

theorem productLists_length (a : List Axis) : (productLists a).length = 2 ^ a.length := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    simp only [productLists, List.length_append, List.length_map, List.length_cons, pow_succ, ih]
    omega

private theorem derivativeProduct_le (a : List Axis) (h₀ : 0 < a.length) (h₃ : a.length ≤ 3)
    (f g : Test) :
    ‖scalarL2 (testDerivatives a (multiplyTest f g))‖ ≤
      (8 * supFactor) * ‖includeScalar 2 f‖ * ‖includeScalar 2 g‖ := by
  let l := productLists a
  let T (j : Fin l.length) :=
    scalarL2 (multiplyTest (testDerivatives l[j].1 f) (testDerivatives l[j].2 g))
  let D := supFactor * ‖includeScalar 2 f‖ * ‖includeScalar 2 g‖
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg supFactor_nonneg (norm_nonneg _)) (norm_nonneg _)
  have hterm (j : Fin l.length) : ‖T j‖ ≤ D := by
    let p := l[j]
    have hm : p ∈ productLists a := List.getElem_mem j.isLt
    have hlen := (productLists_spec hm).2.2
    change ‖scalarL2 (multiplyTest (testDerivatives p.1 f) (testDerivatives p.2 g))‖ ≤ D
    exact productTerm_l2 p.1 p.2 (hlen.symm ▸ h₀) (hlen.symm ▸ h₃) f g
  rw [ordered_product_expansion, map_sum]
  calc
    _ ≤ ∑ j : Fin l.length, ‖T j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin l.length, D := Finset.sum_le_sum fun j _ => hterm j
    _ = (l.length : ℝ) * D := by simp [nsmul_eq_mul]
    _ ≤ 8 * D := by
      apply mul_le_mul_of_nonneg_right _ hD
      simp only [l, productLists_length, Nat.cast_pow, Nat.cast_ofNat]
      have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h₃
      norm_num at h
      exact h
    _ = _ := by dsimp only [D]; ring

private theorem testMul_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : Test, ‖includeScalar 2 (multiplyTest f g)‖ ≤
      C * ‖includeScalar 2 f‖ * ‖includeScalar 2 g‖ := by
  let N : ℝ := (Fintype.card (Orders 2) : ℝ) * (Fintype.card (Axis × Axis) : ℝ)
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  refine ⟨Real.sqrt N * (8 * supFactor), mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (by norm_num) supFactor_nonneg), ?_⟩
  intro f g
  let D := (8 * supFactor) * ‖includeScalar 2 f‖ * ‖includeScalar 2 g‖
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) supFactor_nonneg)
    (norm_nonneg _)) (norm_nonneg _)
  have hentry (a : Orders 2) (ij : Axis × Axis) :
      ‖scalarJets 2 (multiplyTest f g) a ij‖ ≤ D := by
    obtain ⟨i, j⟩ := ij
    rw [scalarJets_apply]
    change ‖scalarL2 ((if j = 0 then testD i else 0)
      (testDerivatives (List.ofFn a.2) (multiplyTest f g)))‖ ≤ D
    split
    · exact derivativeProduct_le (i :: List.ofFn a.2) (by simp) (by
        simp only [List.length_cons, List.length_ofFn]
        have := a.1.isLt
        omega) f g
    · simpa only [zero_apply, map_zero, norm_zero] using hD
  change ‖scalarJets 2 (multiplyTest f g)‖ ≤ _
  calc
    _ ≤ Real.sqrt N * D := by
      apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hD)
      rw [mul_pow, Real.sq_sqrt hN, PiLp.norm_sq_eq_of_L2]
      calc
        _ ≤ ∑ _ : Orders 2, ∑ _ : Axis × Axis, D ^ 2 := by
          apply Finset.sum_le_sum
          intro a _
          rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.sum_le_sum fun ij _ => pow_le_pow_left₀ (norm_nonneg _) (hentry a ij) 2
        _ = N * D ^ 2 := by simp [N, nsmul_eq_mul, mul_assoc]
    _ = _ := by dsimp only [D]; ring

private theorem scalarMul_exists : ∃ B : ScalarCompletion 2 →L[ℝ] ScalarCompletion 2 →L[ℝ] ScalarCompletion 2,
    ∀ f g, B (includeScalar 2 f) (includeScalar 2 g) = includeScalar 2 (multiplyTest f g) := by
  obtain ⟨C, hC, hb⟩ := testMul_bound
  exact extend_test_bilinear (includeScalar 2) (includeScalar 2) (dense_scalar 2) (dense_scalar 2)
    (multiplyTest.compr₂ (includeScalar 2).toLinearMap) hC hb

/-- Continuous bilinear multiplication in the strong scalar Dirichlet space. -/
def scalarMul : ScalarCompletion 2 →L[ℝ] ScalarCompletion 2 →L[ℝ] ScalarCompletion 2 := scalarMul_exists.choose

theorem scalarMul_test (f g : Test) :
    scalarMul (includeScalar 2 f) (includeScalar 2 g) = includeScalar 2 (multiplyTest f g) :=
  scalarMul_exists.choose_spec f g

theorem scalarMul_apply (u v : ScalarCompletion 2) (x : Space3) :
    scalarDerivativeBCF [] (by simp) (scalarMul u v) x =
      scalarDerivativeBCF [] (by simp) u x * scalarDerivativeBCF [] (by simp) v x := by
  suffices he : scalarDerivativeBCF [] (by simp) (scalarMul u v) =
      scalarDerivativeBCF [] (by simp) u * scalarDerivativeBCF [] (by simp) v by
    rw [he, BoundedContinuousFunction.mul_apply]
  refine (dense_scalar 2).induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro f
  refine (dense_scalar 2).induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro g
  ext y
  rw [scalarMul_test, BoundedContinuousFunction.mul_apply]
  rw [congrFun (scalarDerivativeBCF_test [] (by simp) (multiplyTest f g)) y,
    congrFun (scalarDerivativeBCF_test [] (by simp) f) y,
    congrFun (scalarDerivativeBCF_test [] (by simp) g) y]
  exact multiplyTest_apply f g y

end QG.Scalar.Geometry.Dirichlet
