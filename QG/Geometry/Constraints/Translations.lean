import QG.Geometry.Constraints.Sobolev
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-! Translations of Schwartz functions and their extensions to the weighted completions. -/

noncomputable section

open Asymptotics Filter LineDeriv MeasureTheory Metric Set SchwartzMap
open scoped ENNReal Topology
namespace QG.Geometry
open ScalarModel

/-- Translate a Schwartz function by adding the shift to its argument. -/
def shiftTest (x : Space3) : Test →L[ℝ] Test := compSubConstCLM ℝ (-x)

@[simp] theorem shiftTest_apply (x : Space3) (f : Test) (y : Space3) :
    shiftTest x f y = f (y + x) := by
  simp [shiftTest]

private theorem lineDeriv_shift (v x : Space3) (f : Test) :
    lineDerivOp v (shiftTest x f) = shiftTest x (lineDerivOp v f) := by
  ext y
  rw [lineDerivOp_apply_eq_fderiv, shiftTest_apply, lineDerivOp_apply_eq_fderiv]
  have he : ⇑(shiftTest x f) = fun z => f (z + x) := funext (shiftTest_apply x f)
  rw [he, fderiv_comp_add_right]

private theorem testDerivatives_shift (a : List Axis) (x : Space3) (f : Test) :
    testDerivatives a (shiftTest x f) = shiftTest x (testDerivatives a f) := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    change lineDerivOp (axis i) (testDerivatives a (shiftTest x f)) =
      shiftTest x (lineDerivOp (axis i) (testDerivatives a f))
    rw [ih, lineDeriv_shift]

private theorem norm_le_bracket' (x : Space3) : ‖x‖ ≤ bracket x := by
  apply Real.le_sqrt_of_sq_le
  linarith

private theorem bracket_le_bracket_add_dist (y z : Space3) :
    bracket y ≤ bracket z + dist y z := by
  have hn : ‖y‖ ≤ ‖z‖ + dist y z := by
    rw [dist_eq_norm]
    exact norm_le_insert' _ _
  apply (sq_le_sq₀ (bracket_pos y).le (by positivity [bracket_pos z])).mp
  rw [bracket_sq]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith only [hsq, bracket_sq z,
    mul_nonneg (sub_nonneg.mpr (norm_le_bracket' z)) (dist_nonneg (x := y) (y := z)),
    dist_nonneg (x := y) (y := z)]

private theorem bracket_shift_bound (x y : Space3) : bracket y ≤ (1 + ‖x‖) * bracket (y + x) := by
  have hdist : dist y (y + x) = ‖x‖ := by rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
  have hb := bracket_le_bracket_add_dist y (y + x)
  rw [hdist] at hb
  have hmul := mul_le_mul_of_nonneg_left (one_le_bracket (y + x)) (norm_nonneg x)
  nlinarith only [hb, hmul]

private theorem componentNorm_shift (d : ℕ) (x : Space3) (f : Test) :
    componentNorm d (shiftTest x f) ≤ (1 + ‖x‖) ^ d * componentNorm d f := by
  let g := fun y : Space3 => bracket y ^ d * f y
  let C := (1 + ‖x‖) ^ d
  let G := fun y : Space3 => C • g (y + x)
  have hG : eLpNorm G 4 volume = ‖C‖ₑ * eLpNorm g 4 volume := by
    change eLpNorm (C • (g ∘ (· + x))) 4 volume = _
    rw [eLpNorm_const_smul, eLpNorm_comp_measurePreserving (memLp_weighted d f).aestronglyMeasurable
      (measurePreserving_add_right volume x)]
  have htop : eLpNorm G 4 volume ≠ ∞ := by
    rw [hG]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (memLp_weighted d f).eLpNorm_ne_top
  rw [componentNorm_eq, componentNorm_eq]
  have h := eLpNorm_mono (p := 4) (g := G) (memLp_weighted d (shiftTest x f)).aestronglyMeasurable fun y => by
    simp only [shiftTest_apply, G, g, norm_mul, norm_pow, norm_smul,
      Real.norm_of_nonneg (bracket_pos _).le, Real.norm_of_nonneg (by positivity : 0 ≤ C)]
    rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (bracket_pos y).le (bracket_shift_bound x y) _)
      (norm_nonneg _)
  have hh := ENNReal.toReal_mono htop h
  rw [hG, ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg (by positivity : 0 ≤ C)] at hh
  exact hh

private theorem shiftTest_norm (s d : ℕ) (x : Space3) (f : Test) :
    ‖includeTest s d (shiftTest x f)‖ ≤ (1 + ‖x‖) ^ (d + s) * ‖includeTest s d f‖ := by
  refine includeTest_norm_le (by positivity) fun a ha => ?_
  rw [testDerivatives_shift]
  exact (componentNorm_shift (d + a.length) x (testDerivatives a f)).trans
    (mul_le_mul (pow_le_pow_right₀ (by simp) (Nat.add_le_add_left ha d))
      (derivative_le_norm s d f ha) (componentNorm_nonneg _ _) (by positivity))

/-- Translation on the weighted Sobolev completion. -/
def sobShift (s d : ℕ) (x : Space3) : Sob s d →L[ℝ] Sob s d :=
  ((includeTest s d ∘L shiftTest x).toLinearMap).extendOfNorm (includeTest s d).toLinearMap

theorem sobShift_test (s d : ℕ) (x : Space3) (f : Test) :
    sobShift s d x (includeTest s d f) = includeTest s d (shiftTest x f) :=
  LinearMap.extendOfNorm_eq (dense_tests s d) ⟨_, shiftTest_norm s d x⟩ f

theorem sobShift_norm (s d : ℕ) (x : Space3) (u : Sob s d) :
    ‖sobShift s d x u‖ ≤ (1 + ‖x‖) ^ (d + s) * ‖u‖ :=
  LinearMap.norm_extendOfNorm_apply_le (dense_tests s d) _ (shiftTest_norm s d x) u

private theorem lineDeriv_comm (v w : Space3) (f : Test) :
    lineDerivOp v (lineDerivOp w f) = lineDerivOp w (lineDerivOp v f) := by
  ext x
  have hd : ContDiff ℝ 2 (⇑f) := f.smooth 2
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hd.fderiv_right (by norm_num)
  have hf := hfd.differentiable one_ne_zero x
  have hs := hd.contDiffAt.isSymmSndFDerivAt (x := x) (by norm_num)
  have he (u : Space3) : (⇑(lineDerivOp u f) : Space3 → ℝ) = fun y => fderiv ℝ f y u := rfl
  rw [lineDerivOp_apply_eq_fderiv, lineDerivOp_apply_eq_fderiv, he, he]
  simpa [fderiv_clm_apply hf (differentiableAt_const _)] using hs v w

private theorem testDerivatives_lineDeriv (a : List Axis) (v : Space3) (f : Test) :
    testDerivatives a (lineDerivOp v f) = lineDerivOp v (testDerivatives a f) := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    change lineDerivOp (axis i) (testDerivatives a (lineDerivOp v f)) =
      lineDerivOp v (lineDerivOp (axis i) (testDerivatives a f))
    rw [ih, lineDeriv_comm]

private def shiftError (f : Test) (h : Space3) : Test :=
  shiftTest h f - f - lineDerivOp h f

private theorem testDerivatives_shiftError (a : List Axis) (f : Test) (h : Space3) :
    testDerivatives a (shiftError f h) = shiftError (testDerivatives a f) h := by
  simp [shiftError, testDerivatives_shift, testDerivatives_lineDeriv]

private abbrev decayOrder := (volume : Measure Space3).integrablePower

private def envelope (y : Space3) : ℝ := (1 + ‖y‖) ^ (-(decayOrder : ℝ))

private theorem envelope_nonneg (y : Space3) : 0 ≤ envelope y := by
  unfold envelope
  positivity

private theorem envelope_memLp : MemLp envelope 4 volume := by
  have hc : Continuous envelope := by
    unfold envelope
    exact (continuous_const.add continuous_norm).rpow_const (fun x => Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg x)).ne')
  have hi := (volume : Measure Space3).integrable_pow_neg_integrablePower
  refine (integrable_norm_rpow_iff hc.aestronglyMeasurable (by norm_num) ENNReal.ofNat_ne_top).1 ?_
  have hcoe : (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) := by norm_num
  simp only [hcoe, Real.rpow_natCast]
  refine hi.mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
  change ‖‖envelope y‖ ^ (4 : ℕ)‖ ≤ envelope y
  have hle : envelope y ≤ 1 := by
    exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.mpr (Nat.cast_nonneg _))
  simp only [norm_pow, Real.norm_of_nonneg (envelope_nonneg _)]
  calc
    _ = envelope y * envelope y ^ 3 := by ring
    _ ≤ envelope y * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (envelope_nonneg y) hle) (envelope_nonneg y)
    _ = _ := mul_one _

private def taylorConstant (f : Test) (p : ℕ) : ℝ :=
  (2 : ℝ) ^ (p + decayOrder) *
    ((2 : ℝ) ^ (p + decayOrder) *
      ((Finset.Iic (p + decayOrder, 2)).sup (schwartzSeminormFamily ℝ Space3 ℝ)) f)

private theorem taylorConstant_nonneg (f : Test) (p : ℕ) : 0 ≤ taylorConstant f p := by
  unfold taylorConstant
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (apply_nonneg _ _))

private theorem hessian_local_bound (f : Test) (p : ℕ) (y z : Space3)
    (hz : z ∈ closedBall y 1) :
    ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ taylorConstant f p / (1 + ‖y‖) ^ (p + decayOrder) := by
  let m := p + decayOrder
  have hnorm : 1 + ‖y‖ ≤ 2 * (1 + ‖z‖) := by
    have hn : ‖y‖ ≤ ‖z‖ + dist z y := by
      rw [dist_eq_norm, norm_sub_rev]
      exact norm_le_insert' _ _
    have hd : dist z y ≤ 1 := hz
    linarith only [hn, hd, norm_nonneg z]
  have hb := pow_le_pow_left₀ (show 0 ≤ 1 + ‖y‖ by positivity) hnorm m
  rw [mul_pow] at hb
  have hg := one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m, 2)) (k := m) (n := 2) le_rfl le_rfl f z
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at hg
  apply (le_div_iff₀ (by positivity : 0 < (1 + ‖y‖) ^ (p + decayOrder))).2
  calc
    _ ≤ (2 : ℝ) ^ m * ((1 + ‖z‖) ^ m * ‖fderiv ℝ (fderiv ℝ f) z‖) := by
      rw [← mul_assoc, mul_comm ‖fderiv ℝ (fderiv ℝ f) z‖]
      exact mul_le_mul_of_nonneg_right hb (norm_nonneg (fderiv ℝ (fderiv ℝ f) z))
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)

private theorem weighted_shiftError_pointwise (f : Test) (p : ℕ) {h : Space3}
    (hh : ‖h‖ ≤ 1) (y : Space3) :
    ‖bracket y ^ p * shiftError f h y‖ ≤
      (taylorConstant f p * ‖h‖ ^ 2) * envelope y := by
  let M := taylorConstant f p / (1 + ‖y‖) ^ (p + decayOrder)
  have hM : 0 ≤ M := div_nonneg (taylorConstant_nonneg f p) (by positivity)
  have hfd₁ : ContDiff ℝ 1 (fderiv ℝ f) := (f.smooth 2).fderiv_right (by norm_num)
  have hfd := hfd₁.differentiable one_ne_zero
  have hgrad (z : Space3) (hz : z ∈ closedBall y ‖h‖) :
      ‖fderiv ℝ f z - fderiv ℝ f y‖ ≤ M * ‖h‖ := by
    have hzy : ‖z - y‖ ≤ ‖h‖ := by simpa [dist_eq_norm] using hz
    apply (Convex.norm_image_sub_le_of_norm_fderiv_le (fun w _ => hfd w)
      (fun w hw => hessian_local_bound f p y w hw) (convex_closedBall y 1)
      (mem_closedBall_self zero_le_one) (closedBall_subset_closedBall hh hz)).trans
    exact mul_le_mul_of_nonneg_left hzy hM
  let R : Space3 → ℝ := fun z => f z - (fderiv ℝ f y) z
  have hR (z : Space3) : HasFDerivAt R (fderiv ℝ f z - fderiv ℝ f y) z :=
    (f.hasFDerivAt z).sub (ContinuousLinearMap.hasFDerivAt _)
  have hy : y ∈ closedBall y ‖h‖ := mem_closedBall_self (norm_nonneg _)
  have hyh : y + h ∈ closedBall y ‖h‖ := by simp [dist_eq_norm]
  have hrem := (convex_closedBall y ‖h‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hR z).hasFDerivWithinAt) hgrad hy hyh
  have he : shiftError f h y = R (y + h) - R y := by
    simp only [shiftError, _root_.sub_apply, shiftTest_apply, lineDerivOp_apply_eq_fderiv, R, map_add]
    ring
  have hnorm : ‖shiftError f h y‖ ≤ M * ‖h‖ ^ 2 := by
    rw [he]
    simpa [sq, mul_assoc, add_sub_cancel_left] using hrem
  have hb : bracket y ≤ 1 + ‖y‖ := by
    apply (sq_le_sq₀ (bracket_pos y).le (by positivity)).mp
    rw [bracket_sq]
    nlinarith only [norm_nonneg y]
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (bracket_pos _).le]
  calc
    _ ≤ (1 + ‖y‖) ^ p * (M * ‖h‖ ^ 2) :=
      mul_le_mul (pow_le_pow_left₀ (bracket_pos _).le hb _) hnorm (norm_nonneg _) (by positivity)
    _ = _ := by
      dsimp [M, envelope]
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, pow_add]
      field_simp

private theorem componentNorm_shiftError (f : Test) (p : ℕ) {h : Space3} (hh : ‖h‖ ≤ 1) :
    componentNorm p (shiftError f h) ≤
      taylorConstant f p * ‖h‖ ^ 2 * (eLpNorm envelope 4 volume).toReal := by
  let C := taylorConstant f p * ‖h‖ ^ 2
  have hC : 0 ≤ C := mul_nonneg (taylorConstant_nonneg f p) (sq_nonneg _)
  have h := eLpNorm_mono (p := 4) (g := C • envelope)
    (memLp_weighted p (shiftError f h)).aestronglyMeasurable fun y => by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC, Real.norm_of_nonneg (envelope_nonneg y)]
      exact weighted_shiftError_pointwise f p hh y
  have hreal := ENNReal.toReal_mono (envelope_memLp.const_smul C).eLpNorm_ne_top h
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg hC] at hreal
  exact (componentNorm_eq _ _).trans_le hreal

private theorem shiftError_isBigO (s d : ℕ) (f : Test) :
    (fun h => includeTest s d (shiftError f h)) =O[𝓝 (0 : Space3)] fun h => ‖h‖ ^ 2 := by
  let C (a : Orders s) :=
    taylorConstant (testDerivatives (List.ofFn a.2) f) (d + a.1.val)
  let K := ∑ a, C a
  let L := (eLpNorm envelope 4 volume).toReal
  have hC (a : Orders s) : 0 ≤ C a := taylorConstant_nonneg _ _
  have hK : 0 ≤ K := Finset.sum_nonneg fun a _ => hC a
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  refine isBigO_iff.2 ⟨K * L, ?_⟩
  filter_upwards [ball_mem_nhds (0 : Space3) zero_lt_one] with h hh
  have hh₁ : ‖h‖ ≤ 1 := (by simpa [mem_ball, dist_zero_right] using hh : ‖h‖ < 1).le
  rw [Real.norm_of_nonneg (sq_nonneg ‖h‖)]
  refine includeTest_norm_le (by positivity) fun a ha => ?_
  rw [testDerivatives_shiftError]
  let b : Orders s := ⟨⟨a.length, Nat.lt_succ_of_le ha⟩, a.get⟩
  have hb : taylorConstant (testDerivatives a f) (d + a.length) = C b := by
    simp [C, b, List.ofFn_get]
  apply (componentNorm_shiftError (testDerivatives a f) (d + a.length) hh₁).trans
  rw [hb]
  change C b * ‖h‖ ^ 2 * L ≤ K * L * ‖h‖ ^ 2
  rw [mul_right_comm K]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun a _ => hC a) (Finset.mem_univ b)) (sq_nonneg _)) hL

private def shiftDifferential (s d : ℕ) (f : Test) (x : Space3) : Space3 →L[ℝ] Sob s d :=
  ∑ i : Axis, (PiLp.proj 2 (fun _ : Axis => ℝ) i).smulRight
    (includeTest s d (shiftTest x (testD i f)))

private theorem lineDeriv_coords (f : Test) (h : Space3) :
    lineDerivOp h f = ∑ i : Axis, h i • testD i f := by
  have hb : ∑ i : Axis, h i • axis i = h := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, axis] using
      (EuclideanSpace.basisFun Axis ℝ).sum_repr h
  ext y
  simp only [lineDerivOp_apply_eq_fderiv, _root_.sum_apply, _root_.smul_apply]
  change fderiv ℝ f y h = ∑ i : Axis, h i • fderiv ℝ f y (axis i)
  simp_rw [← map_smul, ← map_sum, hb]

private theorem shiftDifferential_apply (s d : ℕ) (f : Test) (x h : Space3) :
    shiftDifferential s d f x h = includeTest s d (lineDerivOp h (shiftTest x f)) := by
  rw [lineDeriv_shift, lineDeriv_coords]
  simp only [shiftDifferential, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
    map_sum, map_smul]
  rfl

private theorem hasFDerivAt_shiftTest (s d : ℕ) (f : Test) (x : Space3) :
    HasFDerivAt (fun y => includeTest s d (shiftTest y f)) (shiftDifferential s d f x) x := by
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  have he (h : Space3) : shiftTest (x + h) f = shiftTest h (shiftTest x f) := by
    ext y
    simp [add_assoc, add_comm x h]
  simp_rw [he, shiftDifferential_apply, ← map_sub]
  exact (shiftError_isBigO s d (shiftTest x f)).trans_isLittleO (isLittleO_norm_pow_id one_lt_two)

theorem smooth_shiftTest (s d : ℕ) (f : Test) (m : ℕ) :
    ContDiff ℝ m (fun x => includeTest s d (shiftTest x f)) := by
  induction m generalizing f with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (hasFDerivAt_shiftTest s d f x).continuousAt)
  | succ m ih =>
    refine contDiff_succ_iff_hasFDerivAt.mpr
      ⟨shiftDifferential s d f, ?_, hasFDerivAt_shiftTest s d f⟩
    unfold shiftDifferential
    refine ContDiff.sum fun i _ => ?_
    exact contDiff_const.smulRight (ih (testD i f))

theorem continuous_sobShift (s d : ℕ) (u : Sob s d) :
    Continuous (fun x => sobShift s d x u) := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr ?_
  intro ε hε
  let C := (2 + ‖x‖) ^ (d + s)
  have hC : 0 < C := by positivity
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp (dense_tests s d) u (ε / (4 * C)) (by positivity)
  have hf' : ‖u - includeTest s d f‖ < ε / (4 * C) := by simpa [dist_eq_norm] using hf
  have hcont : Continuous (fun y => sobShift s d y (includeTest s d f)) := by
    simp_rw [sobShift_test]
    exact (smooth_shiftTest s d f 0).continuous
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := x)) (ε / 2) (by positivity)
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun y hy => ?_⟩
  have hyx : dist y x < 1 := hy.trans_le (min_le_left _ _)
  have hny : ‖y‖ ≤ 1 + ‖x‖ := by
    rw [dist_eq_norm] at hyx
    linarith only [hyx, norm_le_insert' y x]
  have hbound (z : Space3) (hz : ‖z‖ ≤ 1 + ‖x‖) :
      dist (sobShift s d z u) (sobShift s d z (includeTest s d f)) < ε / 4 := by
    rw [dist_eq_norm, ← map_sub]
    calc
      _ ≤ (1 + ‖z‖) ^ (d + s) * ‖u - includeTest s d f‖ := sobShift_norm s d z _
      _ ≤ C * ‖u - includeTest s d f‖ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (norm_nonneg _)
      _ < C * (ε / (4 * C)) := mul_lt_mul_of_pos_left hf' hC
      _ = ε / 4 := by field_simp [hC.ne']
  refine (dist_triangle4 _ (sobShift s d y (includeTest s d f))
    (sobShift s d x (includeTest s d f)) _).trans_lt ?_
  have hleft := hbound y hny
  have hmid := hδ' (hy.trans_le (min_le_right _ _))
  have hright := hbound x (by linarith)
  rw [dist_comm] at hright
  linarith only [hleft, hmid, hright]

end QG.Geometry
