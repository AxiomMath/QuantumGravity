import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCollarCauchy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Rapid derivative bounds for the error of the real Cauchy cutoff. -/

noncomputable section

open Filter LineDeriv MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped Classical ComplexConjugate ContDiff LineDeriv SchwartzMap Topology

namespace QG.Scalar.Binding

open PressureFillingSemiclassical (Spatial exteriorProjection)
open PressureFillingSmoothCollarMomentum (gatedCollarMomentum)
open PressureFillingWeylHilbert (ComponentSpace)
open private positionScaleEquiv from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCollarPotentialTail
open private exterior_ae from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingSemiclassical

private def collarBumpFunction {r R : ℝ} (hr : 0 < r) (hR : r < R) : ContDiffBump (0 : Space3) :=
  ⟨r, R, hr, hR⟩

/-- The real compact cutoff in the normalized position chart. -/
def collarBump {r R : ℝ} (hr : 0 < r) (hR : r < R) : Test :=
  (collarBumpFunction hr hR).hasCompactSupport.toSchwartzMap (collarBumpFunction hr hR).contDiff

theorem collarBump_one {r R : ℝ} (hr : 0 < r) (hR : r < R) {x : Space3} (hx : ‖x‖ ≤ r) :
    collarBump hr hR x = 1 :=
  (collarBumpFunction hr hR).one_of_mem_closedBall (by simpa only [Metric.mem_closedBall, dist_zero_right] using show ‖x‖ ≤ (collarBumpFunction hr hR).rIn from hx)

private def dilateCollarTest {t : ℝ} (ht : 0 < t) (χ : Test) : Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (positionScaleEquiv ht) χ

/-- The compact cutoff to pass literally to `PressureFillingCauchyInverse.cutSlice`. -/
def scaledCollarCutoff {a : ℝ} (ha : 0 < a) (χ : Test) : Test :=
  dilateCollarTest (inv_pos.mpr ha) χ

theorem scaledCollarCutoff_apply {a : ℝ} (ha : 0 < a) (χ : Test) (y : Space3) :
    scaledCollarCutoff ha χ y = χ (a⁻¹ • y) := rfl

theorem scaledCollarCutoff_bump_support {a r R : ℝ} (ha : 0 < a) (hr : 0 < r) (hR : r < R) :
    HasCompactSupport (scaledCollarCutoff ha (collarBump hr hR) : Space3 → ℝ) :=
  (collarBumpFunction hr hR).hasCompactSupport.comp_homeomorph
    (positionScaleEquiv (inv_pos.mpr ha)).toHomeomorph

/-- The physical cutoff stays between zero and one. -/
theorem scaledCollarCutoff_bump_range {a r R : ℝ} (ha : 0 < a) (hr : 0 < r) (hR : r < R)
    (y : Space3) : 0 ≤ scaledCollarCutoff ha (collarBump hr hR) y ∧
      scaledCollarCutoff ha (collarBump hr hR) y ≤ 1 :=
  ⟨(collarBumpFunction hr hR).nonneg, (collarBumpFunction hr hR).le_one⟩

/-- The cutoff used in the physical Cauchy slice has support in the scaled
closed ball. -/
theorem scaledCollarCutoff_bump_tsupport {a r R : ℝ} (ha : 0 < a) (hr : 0 < r) (hR : r < R) :
    tsupport (scaledCollarCutoff ha (collarBump hr hR) : Space3 → ℝ) ⊆
      Metric.closedBall 0 (a * R) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  by_contra hOff
  apply hy
  change collarBumpFunction hr hR (a⁻¹ • y) = 0
  apply (collarBumpFunction hr hR).zero_of_le_dist
  change R ≤ dist (a⁻¹ • y) 0
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hOff
  calc
    R = a⁻¹ * (a * R) := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    _ ≤ a⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hOff.le (inv_nonneg.mpr ha.le)

private theorem collarTestDerivative_dilate {t : ℝ} (ht : 0 < t) (χ : Test) (is : List Axis) :
    collarTestDerivative is (dilateCollarTest ht χ) = t ^ is.length • dilateCollarTest ht (collarTestDerivative is χ) := by
  induction is with
  | nil => simp [collarTestDerivative]
  | cons i is ih =>
    simp only [collarTestDerivative, ih, lineDerivOp_smul, List.length_cons]
    unfold dilateCollarTest
    rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv]
    rw [show positionScaleEquiv ht (axis i) = t • axis i from rfl, lineDerivOp_left_smul,
      map_smul, smul_smul, ← pow_succ]

private def cutMaskDerivative (χ : Test) : List Axis → Space3 → ℝ
  | [] => fun y => χ y - 1
  | i :: is => collarTestDerivative (i :: is) χ

private theorem cutMaskDerivative_temperate (χ : Test) (is : List Axis) :
    (cutMaskDerivative χ is).HasTemperateGrowth := by
  cases is with
  | nil => exact χ.hasTemperateGrowth.sub (Function.HasTemperateGrowth.const 1)
  | cons i is => exact (collarTestDerivative (i :: is) χ).hasTemperateGrowth

private theorem cutMaskDerivative_next (χ : Test) (i : Axis) (is : List Axis) (y : Space3) :
    fderiv ℝ (cutMaskDerivative χ is) y (axis i) = cutMaskDerivative χ (i :: is) y := by
  cases is with
  | nil =>
    change fderiv ℝ (fun y => χ y - 1) y (axis i) = ∂_{axis i} χ y
    rw [fderiv_sub_const, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  | cons j js => rfl

private theorem cutMaskDerivative_zero {r : ℝ} (χ : Test) (hOne : ∀ y : Space3, ‖y‖ < r → χ y = 1)
    (is : List Axis) {x : Space3} (hx : ‖x‖ < r) : cutMaskDerivative χ is x = 0 := by
  induction is generalizing x with
  | nil => exact sub_eq_zero.mpr (hOne x hx)
  | cons i is ih =>
    have hLocal : cutMaskDerivative χ is =ᶠ[𝓝 x] (fun _ => 0) :=
      (isOpen_lt continuous_norm continuous_const).eventually_mem hx |>.mono fun y hy => ih hy
    rw [← cutMaskDerivative_next, hLocal.fderiv_eq, fderiv_const_apply, zero_apply]

private def cutMaskBound (χ : Test) (is : List Axis) : ℝ :=
  1 + SchwartzMap.seminorm ℝ 0 0 (collarTestDerivative is χ)

private theorem cutMaskBound_nonneg (χ : Test) (is : List Axis) : 0 ≤ cutMaskBound χ is := by
  unfold cutMaskBound
  positivity

private theorem norm_cutMaskDerivative_le (χ : Test) (is : List Axis) (x : Space3) :
    ‖cutMaskDerivative χ is x‖ ≤ cutMaskBound χ is := by
  cases is with
  | nil =>
    exact (norm_sub_le (χ x) 1).trans (by
      simp only [cutMaskBound, collarTestDerivative, norm_one]
      have hχ := SchwartzMap.norm_le_seminorm ℝ χ x
      linarith)
  | cons i is =>
    exact (SchwartzMap.norm_le_seminorm ℝ (collarTestDerivative (i :: is) χ) x).trans
      (le_add_of_nonneg_left zero_le_one)

private theorem cutMaskDerivative_scaled {a : ℝ} (ha : 0 < a) (χ : Test) (is : List Axis) (x : Space3) :
    cutMaskDerivative (scaledCollarCutoff ha χ) is (a • x) = a⁻¹ ^ is.length * cutMaskDerivative χ is x := by
  have hx : a⁻¹ • a • x = x := by rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  cases is with
  | nil => simp only [cutMaskDerivative, scaledCollarCutoff_apply, hx, List.length_nil, pow_zero, one_mul]
  | cons i is =>
    simp only [cutMaskDerivative, scaledCollarCutoff, collarTestDerivative_dilate]
    simp only [smul_apply, smul_eq_mul, dilateCollarTest, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
    change a⁻¹ ^ (i :: is).length * collarTestDerivative (i :: is) χ (a⁻¹ • a • x) = _
    rw [hx]

/-- The actual error of multiplying a Cauchy potential by the physical cutoff. -/
def collarCutError (χ q : Test) : Test := SchwartzMap.smulLeftCLM ℝ (⇑χ) q - q

private def cutDerivativeTerm (χ : Test) (ls rs : List Axis) (q : Test) : Test :=
  SchwartzMap.smulLeftCLM ℝ (cutMaskDerivative χ ls) (collarTestDerivative rs q)

private theorem cutDerivativeTerm_apply (χ : Test) (ls rs : List Axis) (q : Test) (y : Space3) :
    cutDerivativeTerm χ ls rs q y = cutMaskDerivative χ ls y * collarTestDerivative rs q y := by
  exact SchwartzMap.smulLeftCLM_apply_apply (cutMaskDerivative_temperate χ ls) _ _

private theorem cutDerivativeTerm_nil (χ q : Test) : cutDerivativeTerm χ [] [] q = collarCutError χ q := by
  ext y
  simp only [cutDerivativeTerm_apply, cutMaskDerivative, collarTestDerivative, collarCutError,
    sub_apply, SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth, smul_eq_mul]
  ring

private theorem cutDerivativeTerm_leibniz (χ : Test) (i : Axis) (ls rs : List Axis) (q : Test) :
    ∂_{axis i} (cutDerivativeTerm χ ls rs q) =
      cutDerivativeTerm χ (i :: ls) rs q + cutDerivativeTerm χ ls (i :: rs) q := by
  ext y
  have hFun : (cutDerivativeTerm χ ls rs q : Space3 → ℝ) =
      fun x => cutMaskDerivative χ ls x * collarTestDerivative rs q x :=
    funext (cutDerivativeTerm_apply χ ls rs q)
  have hMask : DifferentiableAt ℝ (cutMaskDerivative χ ls) y :=
    (cutMaskDerivative_temperate χ ls).1.differentiable (by decide) y
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hFun,
    fderiv_fun_mul hMask (collarTestDerivative rs q).differentiableAt]
  simp only [add_apply, smul_apply, smul_eq_mul,
    cutMaskDerivative_next, cutDerivativeTerm_apply]
  rw [collarTestDerivative, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  ring

/-- The normalized Lebesgue L² norm of a real potential in position space. -/
def collarTestLp {a : ℝ} (ha : 0 < a) (q : Test) : Spatial := (collarPositionTest ha q).toLp 2 volume

/-- The cutoff estimates in normalized position space give the exact same
Lebesgue L² norm in the physical radian Fourier coordinates. -/
theorem norm_collarTestLp_eq_fourier {a : ℝ} (ha : 0 < a) (q : Test) :
    ‖collarTestLp ha q‖ = ‖(transformSchwartz q).toLp 2 volume‖ := by
  have hParseval : (∫ k, ‖transformSchwartz q k‖ ^ (2 : ℕ)) = ∫ y, q y * q y := by
    apply Complex.ofReal_injective
    rw [← transformSchwartz_parseval q q, ← integral_complex_ofReal]
    apply integral_congr_ae
    refine ae_of_all _ fun k => ?_
    simpa only [Complex.ofReal_pow] using (Complex.conj_mul' (transformSchwartz q k)).symm
  have hPow : (a ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = a ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast (a ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul ha.le,
      show (3 / 2 : ℝ) * (2 : ℕ) = 3 by norm_num]
    exact Real.rpow_natCast a 3
  have hPosition : (∫ x, ‖collarPositionTest ha q x‖ ^ (2 : ℕ)) = ∫ y, q y * q y := by
    simp_rw [collarPositionTest_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg ha.le _), mul_pow, hPow, Real.norm_eq_abs, sq_abs]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (fun y => q y ^ (2 : ℕ)) a (hR := ha.le)]
    simp only [finrank_euclideanSpace_fin, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]
    simp only [pow_two]
  change ‖(collarPositionTest ha q).toLp 2 volume‖ = ‖(transformSchwartz q).toLp 2 volume‖
  rw [SchwartzMap.norm_toLp' (by norm_num) (by norm_num),
    SchwartzMap.norm_toLp' (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, hPosition, hParseval]

private theorem collarTestLp_add {a : ℝ} (ha : 0 < a) (f g : Test) :
    collarTestLp ha (f + g) = collarTestLp ha f + collarTestLp ha g := by
  have h : collarPositionTest ha (f + g) = collarPositionTest ha f + collarPositionTest ha g := by
    ext x
    simp only [collarPositionTest_apply, add_apply, Complex.ofReal_add, mul_add]
  change (SchwartzMap.toLpCLM ℝ ℂ 2 volume) (collarPositionTest ha (f + g)) = _
  rw [h, map_add]
  rfl

private theorem collarTestDerivative_add (is : List Axis) (f g : Test) :
    collarTestDerivative is (f + g) = collarTestDerivative is f + collarTestDerivative is g := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [collarTestDerivative, ih, lineDerivOp_add]

private theorem cutDerivativeTerm_norm {a r : ℝ} (ha : 0 < a) (χ : Test)
    (hOne : ∀ x : Space3, ‖x‖ < r → χ x = 1) (ls rs : List Axis) (q : Test) :
    ‖collarTestLp ha (cutDerivativeTerm (scaledCollarCutoff ha χ) ls rs q)‖ ≤
      (a⁻¹ ^ ls.length * cutMaskBound χ ls) * collarDerivativeExteriorNorm ha r rs q := by
  let p := collarPositionTest ha (cutDerivativeTerm (scaledCollarCutoff ha χ) ls rs q)
  let v := collarPositionTest ha (collarTestDerivative rs q)
  change ‖p.toLp 2 volume‖ ≤ _ * ‖exteriorProjection r (v.toLp 2 volume)‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [p.coeFn_toLp 2 volume, v.coeFn_toLp 2 volume, exterior_ae r (v.toLp 2 volume)]
    with x hp hv hExt
  change (p.toLp 2 volume) x = p x at hp
  change (v.toLp 2 volume) x = v x at hv
  change ‖(p.toLp 2 volume) x‖ ≤ _ * ‖exteriorProjection r (v.toLp 2 volume) x‖
  have hEval : p x = (a⁻¹ ^ ls.length * cutMaskDerivative χ ls x : ℝ) * v x := by
    dsimp only [p, v]
    rw [collarPositionTest_apply, collarPositionTest_apply, cutDerivativeTerm_apply, cutMaskDerivative_scaled]
    push_cast
    ring
  rw [hp, hEval, hExt]
  by_cases hx : r ≤ ‖x‖
  · rw [Set.indicator_of_mem (show x ∈ {y : Space3 | r ≤ ‖y‖} from hx), hv, norm_mul,
      Complex.norm_real, norm_mul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr ha.le) _)]
    gcongr
    exact norm_cutMaskDerivative_le χ ls x
  · rw [cutMaskDerivative_zero χ hOne ls (lt_of_not_ge hx), mul_zero, Complex.ofReal_zero, zero_mul, norm_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr ha.le) _) (cutMaskBound_nonneg χ ls))
      (norm_nonneg _)

private def fourPotentialBounds (q p : Test) (Q P : TensorTest) (norm : Test → ℝ) (bound : ℝ → ℝ) : Prop :=
  norm q ≤ bound (-1 / 2) ∧ norm p ≤ bound (1 / 2) ∧
    (∀ i j, norm (Q i j) ≤ bound (-9 / 2)) ∧ (∀ i j, norm (P i j) ≤ bound (-7 / 2))

private def cutTermNorm {a : ℝ} (ha : 0 < a) (χ : Test) (is ls rs : List Axis) (q : Test) : ℝ :=
  ‖collarTestLp ha (collarTestDerivative is (cutDerivativeTerm (scaledCollarCutoff ha χ) ls rs q))‖

private def cutTailBound (K a : ℝ) (n N : ℕ) (readSize C w : ℝ) : ℝ :=
  ((K / a) ^ w * (K / a) ^ n) * (C * (K ^ N)⁻¹ * readSize)

private theorem collarTestDerivative_snoc (is : List Axis) (i : Axis) (q : Test) :
    collarTestDerivative (is ++ [i]) q = collarTestDerivative is (∂_{axis i} q) := by
  induction is with
  | nil => rfl
  | cons j js ih => simp only [List.cons_append, collarTestDerivative, ih]

private theorem cutTermNorm_leibniz {a : ℝ} (ha : 0 < a) (χ : Test) (i : Axis)
    (is ls rs : List Axis) (q : Test) :
    cutTermNorm ha χ (is ++ [i]) ls rs q ≤
      cutTermNorm ha χ is (i :: ls) rs q + cutTermNorm ha χ is ls (i :: rs) q := by
  change ‖collarTestLp ha (collarTestDerivative (is ++ [i]) _)‖ ≤ _
  rw [collarTestDerivative_snoc, cutDerivativeTerm_leibniz, collarTestDerivative_add, collarTestLp_add]
  exact norm_add_le _ _

private theorem cutDerivativeTerm_tail {α β d b ρ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hd : 0 < d) (hρ : 0 < ρ)
    (χ : Test) (hOne : ∀ x : Space3, ‖x‖ < b + ρ → χ x = 1)
    (is ls rs : List Axis) (N : ℕ) :
    ∃ C ≥ 0, ∀ (K a : ℝ), 1 ≤ K → ∀ ha : 0 < a,
      ∀ (h : ComponentSpace Component),
        (∀ j : Component, ∀ᵐ x ∂volume, ¬ ‖x‖ < b → h j x = 0) →
        ∀ (ℏ : ℝ) (z : ℂ) (q p : Test) (Q P : TensorTest),
          CollarCauchyRead ℏ (z • gatedCollarMomentum α β d K a h) q p Q P →
          fourPotentialBounds q p Q P (cutTermNorm ha χ is ls rs)
            (cutTailBound K a (is.length + ls.length + rs.length) N
              (Real.sqrt (2 * ℏ) * (‖z‖ * ‖h‖)) C) := by
  induction is using List.reverseRecOn generalizing ls rs with
  | nil =>
    obtain ⟨C, hC, hTail⟩ := gatedCollarCauchyDerivative_tail (b := b) hα hβ hd hρ rs N
    refine ⟨cutMaskBound χ ls * C, mul_nonneg (cutMaskBound_nonneg χ ls) hC, ?_⟩
    intro K a hK ha h hSupp ℏ z q p Q P hRead
    let readSize := Real.sqrt (2 * ℏ) * (‖z‖ * ‖h‖)
    have hReadSize : 0 ≤ readSize := by dsimp [readSize]; positivity
    have hScale : a⁻¹ ≤ K / a := by
      rw [div_eq_mul_inv]
      exact (one_mul a⁻¹).symm.trans_le (mul_le_mul_of_nonneg_right hK (inv_nonneg.mpr ha.le))
    have hPower : a⁻¹ ^ ls.length ≤ (K / a) ^ ls.length :=
      pow_le_pow_left₀ (inv_nonneg.mpr ha.le) hScale _
    have single (w : ℝ) (v : Test)
        (hv : collarDerivativeExteriorNorm ha (b + ρ) rs v ≤ cutTailBound K a rs.length N readSize C w) :
        cutTermNorm ha χ [] ls rs v ≤ cutTailBound K a (([] : List Axis).length + ls.length + rs.length) N readSize (cutMaskBound χ ls * C) w := by
      calc
        _ ≤ (a⁻¹ ^ ls.length * cutMaskBound χ ls) * collarDerivativeExteriorNorm ha (b + ρ) rs v :=
          cutDerivativeTerm_norm ha χ hOne ls rs v
        _ ≤ (a⁻¹ ^ ls.length * cutMaskBound χ ls) * cutTailBound K a rs.length N readSize C w :=
          mul_le_mul_of_nonneg_left hv (mul_nonneg (pow_nonneg (inv_nonneg.mpr ha.le) _) (cutMaskBound_nonneg χ ls))
        _ ≤ ((K / a) ^ ls.length * cutMaskBound χ ls) * cutTailBound K a rs.length N readSize C w := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hPower (cutMaskBound_nonneg χ ls)) ?_
          unfold cutTailBound
          positivity
        _ = _ := by
          simp only [cutTailBound, List.length_nil, Nat.zero_add, pow_add]
          ring
    have hK' : 0 < K := zero_lt_one.trans_le hK
    obtain ⟨hq, hp, hQ, hP⟩ := hTail K a hK' ha h hSupp ℏ z q p Q P hRead
    exact ⟨single _ q hq, single _ p hp, fun i j => single _ (Q i j) (hQ i j),
      fun i j => single _ (P i j) (hP i j)⟩
  | append_singleton is i ih =>
    obtain ⟨CL, hCL, hLeft⟩ := ih (i :: ls) rs
    obtain ⟨CR, hCR, hRight⟩ := ih ls (i :: rs)
    refine ⟨CL + CR, add_nonneg hCL hCR, ?_⟩
    intro K a hK ha h hSupp ℏ z q p Q P hRead
    let readSize := Real.sqrt (2 * ℏ) * (‖z‖ * ‖h‖)
    have single (w : ℝ) (v : Test)
        (hL : cutTermNorm ha χ is (i :: ls) rs v ≤
          cutTailBound K a (is.length + (i :: ls).length + rs.length) N readSize CL w)
        (hR : cutTermNorm ha χ is ls (i :: rs) v ≤
          cutTailBound K a (is.length + ls.length + (i :: rs).length) N readSize CR w) :
        cutTermNorm ha χ (is ++ [i]) ls rs v ≤
          cutTailBound K a ((is ++ [i]).length + ls.length + rs.length) N readSize (CL + CR) w := by
      refine (cutTermNorm_leibniz ha χ i is ls rs v).trans ((add_le_add hL hR).trans_eq ?_)
      have hLenL : is.length + (i :: ls).length + rs.length = (is ++ [i]).length + ls.length + rs.length := by
        simp only [List.length_cons, List.length_append, List.length_nil]; omega
      have hLenR : is.length + ls.length + (i :: rs).length = (is ++ [i]).length + ls.length + rs.length := by
        simp only [List.length_cons, List.length_append, List.length_nil]; omega
      rw [hLenL, hLenR]
      unfold cutTailBound
      ring
    obtain ⟨hqL, hpL, hQL, hPL⟩ := hLeft K a hK ha h hSupp ℏ z q p Q P hRead
    obtain ⟨hqR, hpR, hQR, hPR⟩ := hRight K a hK ha h hSupp ℏ z q p Q P hRead
    exact ⟨single _ q hqL hqR, single _ p hpL hpR, fun j k => single _ (Q j k) (hQL j k) (hQR j k),
      fun j k => single _ (P j k) (hPL j k) (hPR j k)⟩

/-- One constant for all four errors of the real compact Cauchy cutoff.
Each norm measures the indicated physical Cartesian derivative after the
unitary position pullback. The estimate is uniform in the positive length
a and the gate frequency K ≥ 1, and holds on the same Cauchy potentials at
every derivative list and every decay order. -/
theorem gatedCollarCauchyCutDerivative_tail {α β d b ρ R : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hd : 0 < d) (hρ : 0 < ρ) (hr : 0 < b + ρ) (hR : b + ρ < R)
    (is : List Axis) (N : ℕ) :
    ∃ C ≥ 0, ∀ (K a : ℝ), 1 ≤ K → ∀ ha : 0 < a,
      ∀ (h : ComponentSpace Component),
        (∀ j : Component, ∀ᵐ x ∂volume, ¬ ‖x‖ < b → h j x = 0) →
        ∀ (ℏ : ℝ) (z : ℂ) (q p : Test) (Q P : TensorTest),
          CollarCauchyRead ℏ (z • gatedCollarMomentum α β d K a h) q p Q P →
          let χ := scaledCollarCutoff ha (collarBump hr hR)
          let error (v : Test) := ‖collarTestLp ha (collarTestDerivative is (collarCutError χ v))‖
          let bound (w : ℝ) := ((K / a) ^ w * (K / a) ^ is.length) *
            (C * (K ^ N)⁻¹ * (Real.sqrt (2 * ℏ) * (‖z‖ * ‖h‖)))
          error q ≤ bound (-1 / 2) ∧ error p ≤ bound (1 / 2) ∧
            (∀ i j, error (Q i j) ≤ bound (-9 / 2)) ∧ (∀ i j, error (P i j) ≤ bound (-7 / 2)) := by
  obtain ⟨C, hC, hTail⟩ := cutDerivativeTerm_tail hα hβ hd hρ (collarBump hr hR)
    (fun _ hx => collarBump_one hr hR hx.le) is [] [] N
  refine ⟨C, hC, ?_⟩
  intro K a hK ha h hSupp ℏ z q p Q P hRead
  simpa only [fourPotentialBounds, cutTermNorm, cutDerivativeTerm_nil, cutTailBound,
    List.length_nil, Nat.add_zero] using hTail K a hK ha h hSupp ℏ z q p Q P hRead

end QG.Scalar.Binding
