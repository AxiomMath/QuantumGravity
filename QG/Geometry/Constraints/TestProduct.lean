import QG.Geometry.Constraints.CutoffApproximation
import QG.Geometry.Constraints.Sobolev

/-! The product estimate on Schwartz tests at order at least one. Each
ordered Leibniz term has a factor to which the weighted point evaluation
estimate applies, and the other factor is controlled in weighted `L^4`. -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace QG.Geometry
open ScalarModel

def multiplyTest : Test →ₗ[ℝ] Test →ₗ[ℝ] Test where
  toFun f := (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) f).toLinearMap
  map_add' f g := by
    apply LinearMap.ext
    intro h
    ext x
    simp [SchwartzMap.pairing_apply_apply]
  map_smul' c f := by
    apply LinearMap.ext
    intro g
    ext x
    simp [SchwartzMap.pairing_apply_apply]

theorem multiplyTest_apply (f g : Test) (x : Space3) : multiplyTest f g x = f x * g x := rfl

private theorem multiplyTest_comm (f g : Test) : multiplyTest f g = multiplyTest g f := by
  ext x
  simp only [multiplyTest_apply, mul_comm]

private theorem bracket_pow_mul_weight (d : ℕ) (x : Space3) :
    bracket x ^ d * weight (3 + 4 * d) x = weight 3 x := by
  unfold bracket weight
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    ← Real.rpow_add (by positivity)]
  congr 1
  push_cast
  ring

theorem component_evaluation (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Test) (x : Space3),
      ‖f x‖ ≤ weight (3 + 4 * d) x * (C * ‖includeTest 1 d f‖) := by
  obtain ⟨K, hK, hEval⟩ := exists_weighted_evaluation_constant d
  refine ⟨4 * K, by positivity, fun f x => ?_⟩
  have h := hEval f (f.smooth 1) (memLp_weighted d f)
    (fun i => by rw [← testD_apply]; exact memLp_weighted (d + 1) (testD i f)) x
  change ‖f x‖ ≤ weight (3 + 4 * d) x *
    (K * ((eLpNorm (fun y => bracket y ^ d * f y) 4 volume).toReal +
      ∑ i : Axis, (eLpNorm (fun y => bracket y ^ (d + 1) * partialD f i y) 4 volume).toReal)) at h
  simp_rw [← testD_apply, ← componentNorm_eq] at h
  have hsum : ∑ i : Axis, componentNorm (d + 1) (testD i f) ≤
      3 * ‖includeTest 1 d f‖ := by
    calc
      _ ≤ ∑ _ : Axis, ‖includeTest 1 d f‖ := by
        apply Finset.sum_le_sum
        intro i _
        exact derivative_le_norm 1 d f (a := [i]) (by simp)
      _ = _ := by simp [nsmul_eq_mul]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by unfold weight; positivity))
  calc
    _ ≤ K * (‖includeTest 1 d f‖ + 3 * ‖includeTest 1 d f‖) :=
      mul_le_mul_of_nonneg_left (add_le_add (component_le_norm _ _ _) hsum) hK.le
    _ = _ := by ring

private theorem weighted_test_evaluation (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Test) (x : Space3),
      ‖bracket x ^ d * f x‖ ≤ C * ‖includeTest 1 d f‖ := by
  obtain ⟨K, hK, hEval⟩ := component_evaluation d
  refine ⟨K, hK, fun f x => ?_⟩
  have hw : weight 3 x ≤ 1 := by
    have hp : 0 ≤ weight 3 x := by unfold weight; positivity
    simpa only [Real.norm_of_nonneg hp] using weight_bound 3 x
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (bracket_pos x).le _)]
  calc
    _ ≤ bracket x ^ d * (weight (3 + 4 * d) x * (K * ‖includeTest 1 d f‖)) :=
      mul_le_mul_of_nonneg_left (hEval f x) (pow_nonneg (bracket_pos x).le _)
    _ = weight 3 x * (K * ‖includeTest 1 d f‖) := by rw [← mul_assoc, bracket_pow_mul_weight]
    _ ≤ K * ‖includeTest 1 d f‖ := mul_le_of_le_one_left (by positivity) hw

private theorem firstNorm_testDerivatives_le (s d : ℕ) (f : Test) {a : List Axis}
    (ha : a.length ≤ s) :
    ‖includeTest 1 (d + a.length) (testDerivatives a f)‖ ≤ ‖includeTest (s + 1) d f‖ := by
  apply includeTest_norm_le (norm_nonneg _)
  intro b hb
  have hlen : (b ++ a).length ≤ s + 1 := by
    rw [List.length_append]
    omega
  have h := derivative_le_norm (s + 1) d f hlen
  rw [testDerivatives_append, List.length_append, Nat.add_comm b.length a.length,
    ← Nat.add_assoc] at h
  exact h

private theorem componentNorm_product_le (d e : ℕ) (f g : Test) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x, ‖bracket x ^ d * f x‖ ≤ C) :
    componentNorm (d + e) (multiplyTest f g) ≤ C * componentNorm e g := by
  let F : Function3 := fun x => bracket x ^ d * f x
  let G : Function3 := fun x => bracket x ^ e * g x
  have hg : MemLp G 4 volume := memLp_weighted e g
  have hc : MemLp (C • G) 4 volume := hg.const_smul C
  have hm : AEStronglyMeasurable (fun x => F x * G x) (volume : Measure Space3) :=
    (memLp_weighted d f).aestronglyMeasurable.mul hg.aestronglyMeasurable
  have h : eLpNorm (fun x => F x * G x) 4 volume ≤ eLpNorm (C • G) 4 volume := by
    apply eLpNorm_mono_ae hm
    filter_upwards with x
    change ‖F x * G x‖ ≤ ‖C * G x‖
    calc
      ‖F x * G x‖ = ‖F x‖ * ‖G x‖ := norm_mul _ _
      _ ≤ C * ‖G x‖ := mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)
      _ = ‖C * G x‖ := by rw [norm_mul C (G x), Real.norm_of_nonneg hC]
  have he : (fun x => bracket x ^ (d + e) * multiplyTest f g x) = fun x => F x * G x := by
    funext x
    simp only [multiplyTest_apply, F, G, pow_add]
    ring
  have hr := ENNReal.toReal_mono hc.eLpNorm_ne_top h
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg hC] at hr
  simpa only [componentNorm_eq, he, G] using hr

private theorem ordered_product_expansion (f g : Test) (a : List Axis) :
    testDerivatives a (multiplyTest f g) =
      ∑ j : Fin (productLists a).length,
        multiplyTest (testDerivatives (productLists a)[j].1 f)
          (testDerivatives (productLists a)[j].2 g) := by
  ext x
  have he : (⇑(multiplyTest f g) : Function3) = fun y => f y * g y :=
    funext (multiplyTest_apply f g)
  simp only [testDerivatives_apply, he, spatial_product (fun m : ℕ => f.smooth m)
    (fun m : ℕ => g.smooth m), sum_map_eq_finset, sum_apply, multiplyTest_apply]

private theorem productLists_length (a : List Axis) : (productLists a).length = 2 ^ a.length := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    simp only [productLists, List.length_append, List.length_map, List.length_cons, pow_succ, ih]
    omega

/-- The ordered Sobolev norm at order `s+1` controls the product in offset
`d+e` by the corresponding norms at offsets `d` and `e`. -/
theorem multiplyTest_bound (s d e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : Test,
      ‖includeTest (s + 1) (d + e) (multiplyTest f g)‖ ≤
        C * ‖includeTest (s + 1) d f‖ * ‖includeTest (s + 1) e g‖ := by
  choose K hK hEval using weighted_test_evaluation
  let U := 1 + ∑ n ∈ Finset.range (s + 1), (K (d + n) + K (e + n))
  have hU : 0 < U := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => add_nonneg (hK _).le (hK _).le)
  have hKle (n : ℕ) (hn : n ≤ s) : K (d + n) ≤ U ∧ K (e + n) ≤ U := by
    have hs : K (d + n) + K (e + n) ≤ U - 1 := by
      dsimp [U]
      rw [add_sub_cancel_left]
      exact Finset.single_le_sum (f := fun m => K (d + m) + K (e + m))
        (fun _ _ => add_nonneg (hK _).le (hK _).le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    constructor <;> linarith [hK (d + n), hK (e + n)]
  refine ⟨(2 : ℝ) ^ (s + 1) * U, by positivity, fun f g => ?_⟩
  apply includeTest_norm_le (by positivity)
  intro a ha
  let l := productLists a
  let term (j : Fin l.length) := multiplyTest (testDerivatives l[j].1 f)
    (testDerivatives l[j].2 g)
  let F := ‖includeTest (s + 1) d f‖
  let G := ‖includeTest (s + 1) e g‖
  have hterm (j : Fin l.length) : componentNorm (d + e + a.length) (term j) ≤ U * F * G := by
    let p := l[j]
    obtain ⟨hl, hr, hlen⟩ := productLists_spec (a := a) (p := p) (List.getElem_mem j.isLt)
    have hl' := hl.length_le.trans ha
    have hr' := hr.length_le.trans ha
    have hoff : d + e + a.length = (d + p.1.length) + (e + p.2.length) := by omega
    change componentNorm (d + e + a.length) (multiplyTest (testDerivatives p.1 f)
      (testDerivatives p.2 g)) ≤ U * F * G
    rw [hoff]
    by_cases hp : p.1.length ≤ s
    · have hpoint (x : Space3) : ‖bracket x ^ (d + p.1.length) * testDerivatives p.1 f x‖ ≤ U * F :=
        (hEval _ _ _).trans (mul_le_mul (hKle _ hp).1 (firstNorm_testDerivatives_le s d f hp)
          (norm_nonneg _) hU.le)
      exact (componentNorm_product_le _ _ _ _ (mul_nonneg hU.le (norm_nonneg _)) hpoint).trans
        (mul_le_mul_of_nonneg_left (derivative_le_norm _ _ _ hr')
          (mul_nonneg hU.le (norm_nonneg _)))
    · have hshort : p.2.length ≤ s := by omega
      have hpoint (x : Space3) : ‖bracket x ^ (e + p.2.length) * testDerivatives p.2 g x‖ ≤ U * G :=
        (hEval _ _ _).trans (mul_le_mul (hKle _ hshort).2 (firstNorm_testDerivatives_le s e g hshort)
          (norm_nonneg _) hU.le)
      rw [add_comm, multiplyTest_comm]
      calc
        _ ≤ (U * G) * componentNorm (d + p.1.length) (testDerivatives p.1 f) :=
          componentNorm_product_le _ _ _ _ (mul_nonneg hU.le (norm_nonneg _)) hpoint
        _ ≤ (U * G) * F := mul_le_mul_of_nonneg_left (derivative_le_norm _ _ _ hl')
          (mul_nonneg hU.le (norm_nonneg _))
        _ = _ := by ring
  change ‖weightedL4 (d + e + a.length) (testDerivatives a (multiplyTest f g))‖ ≤
    ((2 : ℝ) ^ (s + 1) * U) * F * G
  rw [ordered_product_expansion, map_sum]
  calc
    _ ≤ ∑ j : Fin l.length, componentNorm (d + e + a.length) (term j) :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin l.length, U * F * G := Finset.sum_le_sum fun j _ => hterm j
    _ = (l.length : ℝ) * (U * F * G) := by simp [nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (s + 1) * (U * F * G) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg
        (mul_nonneg hU.le (norm_nonneg _)) (norm_nonneg _))
      simp only [l, productLists_length, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) ha
    _ = _ := by ring

end QG.Geometry
