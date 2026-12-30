import QG.Geometry.Constraints.Hessian
import QG.Geometry.Constraints.LowFrequency
import QG.Geometry.Constraints.Sobolev

/-! Density of flat Laplacians in the weighted Sobolev completion. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology
namespace QG.Geometry
open ScalarModel

private theorem partialD_dilation (t c : ℝ) (g : Test) (i : Axis) (x : Space3) :
    partialD (fun y => c * g (t • y)) i x = c * t * testD i g (t • x) := by
  let L : Space3 →L[ℝ] Space3 := t • ContinuousLinearMap.id ℝ Space3
  have hg := (g.differentiable (L x)).hasFDerivAt
  have he := (hg.comp x L.hasFDerivAt).const_mul c
  change fderiv ℝ (fun y => c * (⇑g ∘ ⇑L) y) x (axis i) = _
  rw [he.fderiv]
  change c * (fderiv ℝ (⇑g) (L x) (t • axis i)) =
    c * t * (fderiv ℝ (⇑g) (L x) (axis i))
  rw [map_smul, smul_eq_mul, mul_assoc]

private theorem testDerivatives_dilation {t c : ℝ} {r g : Test}
    (hr : (⇑r : Space3 → ℝ) = fun x => c * g (t • x)) (a : List Axis) :
    (⇑(testDerivatives a r) : Space3 → ℝ) =
      fun x => c * t ^ a.length * testDerivatives a g (t • x) := by
  induction a with
  | nil =>
    simpa [testDerivatives] using hr
  | cons i a ih =>
    change partialD (testDerivatives a r) i =
      fun x => c * t ^ (a.length + 1) * testD i (testDerivatives a g) (t • x)
    rw [ih]
    funext x
    rw [partialD_dilation, pow_succ]
    ring

private theorem bracket_dilation {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (x : Space3) :
    t * bracket x ≤ bracket (t • x) := by
  refine (sq_le_sq₀ (mul_nonneg ht.le (bracket_pos x).le) (bracket_pos _).le).mp ?_
  rw [mul_pow, bracket_sq, bracket_sq, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow]
  have ht₂ := pow_le_pow_left₀ ht.le ht₁ 2
  nlinarith only [ht₂]

private theorem integrable_fourth (f : Test) : Integrable (fun x => f x ^ 4) := by
  simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
    (f.memLp 4 volume).integrable_norm_pow (p := 4) (by norm_num)

private theorem l4_dilation_bound {t : ℝ} (ht : 0 < t) {f g : Test}
    (hfg : ∀ x, ‖f x‖ ≤ t * ‖g (t • x)‖) :
    (eLpNorm f 4 volume).toReal ≤ t ^ (1 / 4 : ℝ) * (eLpNorm g 4 volume).toReal := by
  have hnonneg : 0 ≤ ∫ x, g x ^ 4 := integral_nonneg (fun x => by positivity)
  rw [l4_eq, l4_eq, ← Real.mul_rpow ht.le hnonneg]
  refine Real.rpow_le_rpow (integral_nonneg (fun x => by positivity)) ?_ (by norm_num)
  calc
    ∫ x, f x ^ 4 ≤ ∫ x, t ^ 4 * (g (t • x)) ^ 4 := by
      have hg := ((integrable_fourth g).comp_smul ht.ne').const_mul (t ^ 4)
      refine integral_mono (integrable_fourth f) hg fun x => ?_
      have h := pow_le_pow_left₀ (norm_nonneg _) (hfg x) 4
      simpa only [mul_pow, Real.norm_eq_abs, (by decide : Even 4).pow_abs] using h
    _ = t * ∫ x, g x ^ 4 := by
      rw [integral_const_mul, (volume : Measure Space3).integral_comp_smul_of_nonneg
        (fun x => g x ^ 4) t (hR := ht.le), finrank_euclideanSpace, Fintype.card_fin,
        smul_eq_mul]
      field_simp [ht.ne']

private theorem componentNorm_dilation_bound {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    {r g : Test} (hr : (⇑r : Space3 → ℝ) = fun x => t ^ 3 * g (t • x)) (a : List Axis) :
    componentNorm (2 + a.length) (testDerivatives a r) ≤
      t ^ (1 / 4 : ℝ) * componentNorm (2 + a.length) (testDerivatives a g) := by
  rw [componentNorm_eq, componentNorm_eq, ← weightTest_nat, ← weightTest_nat]
  refine l4_dilation_bound ht fun x => ?_
  let n := 2 + a.length
  have hd : testDerivatives a r x = t ^ (n + 1) * testDerivatives a g (t • x) := by
    have h := congrFun (testDerivatives_dilation hr a) x
    change testDerivatives a r x = t ^ 3 * t ^ a.length * testDerivatives a g (t • x) at h
    rw [h, ← pow_add, show 3 + a.length = n + 1 by dsimp [n]; omega]
  change ‖weightTest n (testDerivatives a r) x‖ ≤
    t * ‖weightTest n (testDerivatives a g) (t • x)‖
  rw [congrFun (weightTest_nat n _) x, congrFun (weightTest_nat n _) (t • x), hd]
  simp only [norm_mul, norm_pow, Real.norm_of_nonneg (bracket_pos _).le, Real.norm_of_nonneg ht.le]
  calc
    _ = t * ((t * bracket x) ^ n * ‖testDerivatives a g (t • x)‖) := by rw [pow_succ, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg ht.le (bracket_pos x).le)
        (bracket_dilation ht ht₁ x) n) (norm_nonneg _)) ht.le

private theorem includeTest_dilation_bound (s : ℕ) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    {r g : Test} (hr : (⇑r : Space3 → ℝ) = fun x => t ^ 3 * g (t • x)) :
    ‖includeTest s 2 r‖ ≤ t ^ (1 / 4 : ℝ) * ‖includeTest s 2 g‖ := by
  refine includeTest_norm_le (by positivity) fun a ha => ?_
  exact (componentNorm_dilation_bound ht ht₁ hr a).trans
    (mul_le_mul_of_nonneg_left (derivative_le_norm s 2 g ha) (by positivity))

/-- Flat Laplacians of Schwartz functions are dense in the completion with offset two. -/
theorem dense_lap (s : ℕ) : DenseRange (fun f : Test => includeTest s 2 (testLap f)) := by
  let R := range (fun f : Test => includeTest s 2 (testLap f))
  suffices h : range (includeTest s 2) ⊆ closure R by
    intro z
    have hz := dense_tests s 2 z
    exact closure_minimal h isClosed_closure hz
  rintro _ ⟨f, rfl⟩
  obtain ⟨H, hH, hdecomp⟩ := schwartz_lowFrequency_decomposition f
  let B (t : ℝ) := t ^ (1 / 4 : ℝ) * ‖includeTest s 2 (H t)‖
  have hB : ContinuousAt B 0 :=
    (Real.continuousAt_rpow_const 0 (1 / 4) (Or.inr (by norm_num))).mul
      (((includeTest s 2).continuous.continuousAt.comp hH).norm)
  have hB₀ : B 0 = 0 := by simp [B]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδB⟩ := Metric.continuousAt_iff.mp hB ε hε
  let t := min δ 1 / 2
  have ht : 0 < t := div_pos (lt_min hδ zero_lt_one) (by norm_num)
  have htδ : t < δ := lt_of_lt_of_le (half_lt_self (lt_min hδ zero_lt_one)) (min_le_left _ _)
  have ht₁ : t ≤ 1 := (half_lt_self (lt_min hδ zero_lt_one)).le.trans (min_le_right _ _)
  have hsmall : B t < ε := by
    have hb := hδB (x := t) (by simpa [Real.dist_eq, abs_of_pos ht] using htδ)
    rw [hB₀, Real.dist_eq, sub_zero] at hb
    exact (le_abs_self _).trans_lt hb
  obtain ⟨u, hu⟩ := hdecomp t ht
  have hr : (⇑(f - testLap u) : Space3 → ℝ) = fun x => t ^ 3 * H t (t • x) := by
    funext x
    change f x - testLap u x = _
    rw [testLap_apply, hu]
    ring
  refine ⟨includeTest s 2 (testLap u), ⟨u, rfl⟩, ?_⟩
  rw [dist_eq_norm, ← map_sub]
  exact (includeTest_dilation_bound s ht ht₁ hr).trans_lt hsmall

end QG.Geometry
