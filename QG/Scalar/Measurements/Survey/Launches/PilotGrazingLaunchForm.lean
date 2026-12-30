import QG.Scalar.Measurements.Survey.Launches.PilotGrazingWave
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSchwartz
import QG.Scalar.Measurements.Survey.Apparatus.PilotPlaneWaveNormalForm

/-! Exact inverse-scale expansion of the compact tensor applied to a
grazing Gaussian launch wave. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff Matrix SchwartzMap

open private TensorExpression TensorExpression.input TensorExpression.add TensorExpression.coefficient
  TensorExpression.differentiate TensorExpression.lift TensorExpression.eval TensorExpression.physical
  compactTensorExpression carrierPhase_partial carrierPhase_smooth from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor
open private symbolValue symbol_input symbol_add symbol_coefficient symbol_partial symbol_lift
  from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSymbolExtract
open private grazingSchwartzEval grazingSchwartz_smooth grazingSchwartz_direction
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSchwartz

set_option autoImplicit false
set_option maxHeartbeats 1000000

structure PilotGrazingLaunchTerm where
  coefficient : Space3 → ℂ
  smooth : ContDiff ℝ ∞ coefficient
  compact : HasCompactSupport coefficient
  word : List Axis
  order : ℕ
  poly : MvPolynomial (Fin 3) ℂ

def PilotGrazingLaunchTerm.value (t : PilotGrazingLaunchTerm) (z p : Space3) : ℂ :=
  t.coefficient z * (t.word.map fun i => Complex.I * (p i : ℂ)).prod

private abbrev LaunchPoly := MvPolynomial (Fin 3) ℂ
private abbrev LaunchMatrix := Matrix (Fin 3) (Fin 3) ℂ

private def launchScale (a : Space3 → ℂ) (ha : ContDiff ℝ ∞ a) (t : PilotGrazingLaunchTerm) :
    PilotGrazingLaunchTerm :=
  { t with coefficient := fun x => a x * t.coefficient x
           smooth := ha.mul t.smooth
           compact := t.compact.mul_left }

private def launchCarrier (i : Axis) (t : PilotGrazingLaunchTerm) : PilotGrazingLaunchTerm :=
  { t with word := i :: t.word }

private def launchCoefficient (i : Axis) (t : PilotGrazingLaunchTerm) : PilotGrazingLaunchTerm :=
  { t with coefficient := fun x => fderiv ℝ t.coefficient x (axis i)
           smooth := (t.smooth.fderiv_right (by simp)).clm_apply contDiff_const
           compact := t.compact.fderiv_apply ℝ (axis i)
           order := t.order + 2 }

private def launchEnvelope (Z : LaunchMatrix) (i : Axis) (t : PilotGrazingLaunchTerm) :
    PilotGrazingLaunchTerm :=
  { launchScale (fun _ => Complex.I) contDiff_const t with
    order := t.order + 1, poly := pilotGrazingD Z i t.poly }

private def launchLift (t : PilotGrazingLaunchTerm) : PilotGrazingLaunchTerm :=
  { t with order := t.order + 2 }

private def launchWave (Z : LaunchMatrix) (l : ℝ) (y p : Space3) (q : LaunchPoly) : Space3 → ℂ :=
  pilotGrazingWave l y (l^2 • p) (pilotGrazingEval Z q)

private theorem launchWave_smooth (Z : LaunchMatrix) (l : ℝ) (y p : Space3) (q : LaunchPoly) :
    ContDiff ℝ ∞ (launchWave Z l y p q) := by
  let ξ := l^2 • p
  have hPhase : ContDiff ℝ ∞ (fun z : Space3 => grazingCarrierPhase ξ (z-y)) := by
    simpa only [one_smul, neg_add_eq_sub] using carrierPhase_smooth (-y) ξ 1
  have hArg : ContDiff ℝ ∞ (fun z : Space3 => l • (z-y)) :=
    (contDiff_id.sub contDiff_const).const_smul l
  exact (contDiff_const.mul hPhase).mul ((grazingSchwartz_smooth Z q).comp hArg)

private theorem launchWave_partial (Z : LaunchMatrix) (hZ : Zᵀ = Z) (l : ℝ)
    (y p z : Space3) (q : LaunchPoly) (i : Axis) :
    fderiv ℝ (launchWave Z l y p q) z (axis i) =
      (l : ℂ)^2 * (Complex.I * (p i : ℂ)) * launchWave Z l y p q z +
        (l : ℂ) * Complex.I * launchWave Z l y p (pilotGrazingD Z i q) z := by
  let B : ℂ := (l * Real.sqrt l : ℝ)
  let ξ := l^2 • p
  let E := fun v : Space3 => grazingSchwartzEval Z q (l • (v-y))
  let W := fun v : Space3 => grazingCarrierPhase ξ (v-y)
  have hPhaseSmooth : ContDiff ℝ ∞ W := by
    simpa only [W, one_smul, neg_add_eq_sub] using carrierPhase_smooth (-y) ξ 1
  have hPhasePartial : fderiv ℝ W z (axis i) =
      W z * (Complex.I * ((l : ℂ)^2 * (p i : ℂ))) := by
    simpa only [W, ξ, one_smul, neg_add_eq_sub, Complex.ofReal_one, mul_one,
      PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow] using
      carrierPhase_partial (-y) ξ z 1 i
  let A : Space3 →L[ℝ] Space3 := l • ContinuousLinearMap.id ℝ Space3
  have hArg : HasFDerivAt (fun v : Space3 => l • (v-y)) A z := by
    change HasFDerivAt (fun v => A (v-y)) A z
    exact A.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)
  have hE := ((grazingSchwartz_smooth Z q).differentiable (by simp) (l • (z-y))).hasFDerivAt.comp z hArg
  change HasFDerivAt E _ z at hE
  have hEnvelopePartial : fderiv ℝ E z (axis i) =
      (l : ℂ) * (Complex.I * grazingSchwartzEval Z (pilotGrazingD Z i q) (l • (z-y))) := by
    rw [hE.fderiv]
    change fderiv ℝ (grazingSchwartzEval Z q) (l • (z-y)) (l • axis i) = _
    rw [map_smul, Complex.real_smul,
      show axis i = EuclideanSpace.basisFun (Fin 3) ℝ i from (EuclideanSpace.basisFun_apply (Fin 3) ℝ i).symm,
      grazingSchwartz_direction Z hZ]
  have hSplit : launchWave Z l y p q = fun v => B * (W v * E v) := by
    funext v
    exact mul_assoc (B : ℂ) (W v) (E v)
  conv_lhs => rw [hSplit]
  have hProduct := (((hPhaseSmooth.differentiable (by simp) z).hasFDerivAt).mul
    hE.differentiableAt.hasFDerivAt).const_mul B
  change HasFDerivAt (fun v => B * (W v * E v)) _ z at hProduct
  rw [hProduct.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul,
    hPhasePartial, hEnvelopePartial]
  change B * _ = (l : ℂ)^2 * (Complex.I * (p i : ℂ)) * (B * W z * E z) +
    (l : ℂ) * Complex.I * (B * W z * grazingSchwartzEval Z (pilotGrazingD Z i q) (l • (z-y)))
  ring

private def launchEvaluate (s : List PilotGrazingLaunchTerm) (Z : LaunchMatrix) (l : ℝ)
    (y p z : Space3) : ℂ :=
  (s.map fun t => (l : ℂ)⁻¹ ^ t.order * t.value z p * launchWave Z l y p t.poly z).sum

@[simp] private theorem launchEvaluate_append (s t : List PilotGrazingLaunchTerm) (Z : LaunchMatrix)
    (l : ℝ) (y p z : Space3) :
    launchEvaluate (s ++ t) Z l y p z = launchEvaluate s Z l y p z + launchEvaluate t Z l y p z := by
  simp [launchEvaluate]

private theorem launchEvaluate_smooth (s : List PilotGrazingLaunchTerm) (Z : LaunchMatrix)
    (l : ℝ) (y p : Space3) : ContDiff ℝ ∞ (launchEvaluate s Z l y p) := by
  induction s with
  | nil => exact contDiff_const
  | cons t s ih =>
    exact ((contDiff_const.mul (t.smooth.mul contDiff_const)).mul
      (launchWave_smooth Z l y p t.poly)).add ih

private theorem launchEvaluate_scale (s : List PilotGrazingLaunchTerm) (a : Space3 → ℂ)
    (ha : ContDiff ℝ ∞ a) (Z : LaunchMatrix) (l : ℝ) (y p z : Space3) :
    launchEvaluate (s.map (launchScale a ha)) Z l y p z = a z * launchEvaluate s Z l y p z := by
  induction s with
  | nil => simp [launchEvaluate]
  | cons t s ih =>
    simp only [List.map_cons, launchEvaluate, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [launchScale, PilotGrazingLaunchTerm.value]
    ring

private theorem launch_inverse_two (l : ℂ) (hl : l ≠ 0) (n : ℕ) :
    l^2 * l⁻¹ ^ (n + 2) = l⁻¹ ^ n := by
  calc
    _ = (l * l⁻¹)^2 * l⁻¹ ^ n := by rw [pow_add, mul_pow]; ring
    _ = _ := by rw [mul_inv_cancel₀ hl, one_pow, one_mul]

private theorem launch_inverse_one (l : ℂ) (hl : l ≠ 0) (n : ℕ) :
    l^2 * l⁻¹ ^ (n + 1) = l * l⁻¹ ^ n := by
  calc
    _ = (l * l⁻¹) * l * l⁻¹ ^ n := by rw [pow_succ]; ring
    _ = _ := by rw [mul_inv_cancel₀ hl, one_mul]

private theorem launchEvaluate_lift (s : List PilotGrazingLaunchTerm) (Z : LaunchMatrix)
    (l : ℝ) (hl : 0 < l) (y p z : Space3) :
    (l : ℂ)^2 * launchEvaluate (s.map launchLift) Z l y p z = launchEvaluate s Z l y p z := by
  rw [launchEvaluate, launchEvaluate, List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, launchLift, PilotGrazingLaunchTerm.value, ← mul_assoc,
    launch_inverse_two (l : ℂ) (Complex.ofReal_ne_zero.mpr hl.ne')]

private def launchPartial (Z : LaunchMatrix) (i : Axis) (s : List PilotGrazingLaunchTerm) :
    List PilotGrazingLaunchTerm :=
  s.map (launchCarrier i) ++ s.map (launchCoefficient i) ++ s.map (launchEnvelope Z i)

private theorem launchEvaluate_partial (s : List PilotGrazingLaunchTerm) (Z : LaunchMatrix)
    (hZ : Zᵀ = Z) (l : ℝ) (hl : 0 < l) (y p z : Space3) (i : Axis) :
    fderiv ℝ (launchEvaluate s Z l y p) z (axis i) =
      (l : ℂ)^2 * launchEvaluate (launchPartial Z i s) Z l y p z := by
  have hL : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  induction s with
  | nil =>
    change fderiv ℝ (fun _ : Space3 => (0 : ℂ)) z (axis i) = (l : ℂ)^2 * 0
    simp
  | cons t s ih =>
    let F := fun x => (l : ℂ)⁻¹ ^ t.order * t.value x p * launchWave Z l y p t.poly x
    let C : ℂ := (l : ℂ)⁻¹ ^ t.order
    let M : ℂ := (t.word.map fun i => Complex.I * (p i : ℂ)).prod
    have hCoeff := t.smooth.differentiable (by simp) z
    have hWave := (launchWave_smooth Z l y p t.poly).differentiable (by simp) z
    have hF := (((hCoeff.hasFDerivAt.mul_const M).const_mul C).mul hWave.hasFDerivAt)
    change HasFDerivAt F _ z at hF
    change fderiv ℝ (fun x => F x + launchEvaluate s Z l y p x) z (axis i) = _
    rw [fderiv_fun_add hF.differentiableAt ((launchEvaluate_smooth s Z l y p).differentiable (by simp) z)]
    simp only [add_apply, hF.fderiv, smul_apply, smul_eq_mul,
      launchWave_partial Z hZ, ih, launchPartial, launchEvaluate, List.map_cons,
      List.map_append, List.sum_append, List.sum_cons]
    simp only [C, M, PilotGrazingLaunchTerm.value, launchCarrier, launchCoefficient,
      launchEnvelope, launchScale, List.map_cons, List.prod_cons]
    simp only [mul_add, ← mul_assoc, launch_inverse_two (l : ℂ) hL,
      launch_inverse_one (l : ℂ) hL]
    ring

private def launchTerms (Z : LaunchMatrix) (base : LaunchPoly) (a : Space3 → ℂ)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    {n : ℕ} → TensorExpression n → List PilotGrazingLaunchTerm
  | _, TensorExpression.input => [⟨a, ha, hc, [], 0, base⟩]
  | _, TensorExpression.add e f => launchTerms Z base a ha hc e ++ launchTerms Z base a ha hc f
  | _, TensorExpression.coefficient c hs e => (launchTerms Z base a ha hc e).map
      (launchScale (Complex.ofRealCLM ∘ c) (Complex.ofRealCLM.contDiff.comp hs))
  | _, TensorExpression.differentiate i e => launchPartial Z i (launchTerms Z base a ha hc e)
  | _, TensorExpression.lift e => (launchTerms Z base a ha hc e).map launchLift

private theorem launchTerms_physical (Z : LaunchMatrix) (hZ : Zᵀ = Z) (base : LaunchPoly)
    (a : Space3 → ℂ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (l : ℝ) (hl : 0 < l) (y p : Space3) {n : ℕ} (e : TensorExpression n) :
    TensorExpression.physical e (fun x => a x * launchWave Z l y p base x) =
      fun z => (l : ℂ)^(2*n) * launchEvaluate (launchTerms Z base a ha hc e) Z l y p z := by
  induction e with
  | input =>
    funext z
    simp [TensorExpression.physical, TensorExpression.eval, launchTerms, launchEvaluate,
      PilotGrazingLaunchTerm.value]
  | add e f he hf =>
    funext z
    change TensorExpression.physical e _ z + TensorExpression.physical f _ z = _
    rw [he, hf, launchTerms, launchEvaluate_append, mul_add]
  | coefficient c hs e he =>
    funext z
    change (c z : ℂ) * TensorExpression.physical e _ z = _
    rw [he, launchTerms, launchEvaluate_scale]
    simp only [Function.comp_apply, Complex.ofRealCLM_apply]
    ring
  | differentiate i e he =>
    funext z
    change fderiv ℝ (TensorExpression.physical e _) z (axis i) = _
    rw [he, fderiv_const_mul ((launchEvaluate_smooth _ Z l y p).differentiable (by simp) z),
      launchTerms, smul_apply, smul_eq_mul, launchEvaluate_partial _ Z hZ l hl,
      Nat.mul_succ, pow_add, mul_assoc]
  | lift e he =>
    funext z
    change ((1 : ℝ) : ℂ) * TensorExpression.physical e _ z = _
    rw [he, launchTerms, Nat.mul_succ, pow_add, mul_assoc, launchEvaluate_lift _ Z l hl,
      Complex.ofReal_one, one_mul]

private def launchZero (s : List PilotGrazingLaunchTerm) : List PilotGrazingLaunchTerm :=
  s.filter (fun t => t.order == 0)

@[simp] private theorem launchZero_append (s t : List PilotGrazingLaunchTerm) :
    launchZero (s ++ t) = launchZero s ++ launchZero t := by
  simp [launchZero]

private theorem launchZero_scale (s : List PilotGrazingLaunchTerm) (a : Space3 → ℂ)
    (ha : ContDiff ℝ ∞ a) :
    launchZero (s.map (launchScale a ha)) = (launchZero s).map (launchScale a ha) := by
  simp only [launchZero, List.filter_map, Function.comp_def, launchScale]

private theorem launchZero_partial (s : List PilotGrazingLaunchTerm) (Z : LaunchMatrix) (i : Axis) :
    launchZero (launchPartial Z i s) = (launchZero s).map (launchCarrier i) := by
  simp [launchPartial, launchZero, List.filter_map, Function.comp_def, launchCarrier,
    launchCoefficient, launchEnvelope]

private theorem launchZero_lift (s : List PilotGrazingLaunchTerm) :
    launchZero (s.map launchLift) = [] := by
  simp [launchZero, List.filter_map, Function.comp_def, launchLift]

private def launchSymbol (s : List PilotGrazingLaunchTerm) (z p : Space3) : ℂ :=
  (s.map fun t => t.value z p).sum

private theorem launchSymbol_append (s t : List PilotGrazingLaunchTerm) (z p : Space3) :
    launchSymbol (s ++ t) z p = launchSymbol s z p + launchSymbol t z p := by
  simp [launchSymbol]

private theorem launchSymbol_scale (s : List PilotGrazingLaunchTerm) (a : Space3 → ℂ)
    (ha : ContDiff ℝ ∞ a) (z p : Space3) :
    launchSymbol (s.map (launchScale a ha)) z p = a z * launchSymbol s z p := by
  simp only [launchSymbol, List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, PilotGrazingLaunchTerm.value, launchScale, mul_assoc]

private theorem launchSymbol_carrier (s : List PilotGrazingLaunchTerm) (i : Axis) (z p : Space3) :
    launchSymbol (s.map (launchCarrier i)) z p = (Complex.I * (p i : ℂ)) * launchSymbol s z p := by
  simp only [launchSymbol, List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, PilotGrazingLaunchTerm.value, launchCarrier, List.map_cons, List.prod_cons]
  ring

private theorem launchTerms_principal (Z : LaunchMatrix) (base : LaunchPoly) (a : Space3 → ℂ)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) {n : ℕ} (e : TensorExpression n) :
    let s := launchZero (launchTerms Z base a ha hc e)
    (∀ t ∈ s, t.poly = base) ∧
      ∀ (g : 𝓢(Space3, ℂ)) (z p x : Space3),
        launchSymbol s z p * g x = a z * symbolValue e g z p x := by
  induction e with
  | input =>
    simp [launchTerms, launchZero, launchSymbol, PilotGrazingLaunchTerm.value, symbol_input]
  | add e f he hf =>
    dsimp only at he hf ⊢
    rw [launchTerms, launchZero_append]
    constructor
    · intro t ht
      exact (List.mem_append.mp ht).elim (he.1 t) (hf.1 t)
    · intro g z p x
      rw [launchSymbol_append, add_mul, he.2 g z p x, hf.2 g z p x, symbol_add, mul_add]
  | coefficient c hs e he =>
    dsimp only at he ⊢
    rw [launchTerms, launchZero_scale]
    constructor
    · intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact he.1 u hu
    · intro g z p x
      rw [launchSymbol_scale, mul_assoc, he.2 g z p x, symbol_coefficient]
      simp only [Function.comp_apply, Complex.ofRealCLM_apply]
      ring
  | differentiate i e he =>
    dsimp only at he ⊢
    rw [launchTerms, launchZero_partial]
    constructor
    · intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact he.1 u hu
    · intro g z p x
      rw [launchSymbol_carrier, mul_assoc, he.2 g z p x, symbol_partial]
      ring
  | lift e _ =>
    simp [launchTerms, launchZero_lift, launchSymbol, symbol_lift]

/-- Each term keeps its smooth compactly supported coefficient. The
principal terms leave the Gaussian polynomial unchanged. -/
theorem pilotGrazingLaunchForm (χ : ContDiffBump (0 : Space3)) (i j : Axis)
    (a : Space3 → ℂ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (b : ℂ) :
    let Z := Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)
    let base := MvPolynomial.C b
    ∃ s : List PilotGrazingLaunchTerm,
      (∀ t ∈ s, t.order = 0 → t.poly = base) ∧
      (∀ z p, χ.rOut ≤ ‖z‖ →
        ((s.filter (fun t => t.order == 0)).map fun t => t.value z p).sum =
          a z * grazingCubicSymbol z p i j) ∧
      ∀ l > (0:ℝ), ∀ y p z : Space3,
        let wave := fun q => pilotGrazingWave l y (l^2 • p) (pilotGrazingEval Z q)
        grazingCartesianTensor χ i j (fun x => a x * wave base x) z =
          (l : ℂ)^6 * (s.map fun t =>
            ((l⁻¹:ℝ):ℂ)^t.order * t.value z p * wave t.poly z).sum := by
  intro Z base
  have hZ : Zᵀ = Z := by simp [Z, Matrix.transpose_smul]
  let e := compactTensorExpression χ i j
  let s := launchTerms Z base a ha hc e
  obtain ⟨hPoly, hSymbol⟩ := launchTerms_principal Z base a ha hc e
  refine ⟨s, ?_, ?_, ?_⟩
  · intro t ht ho
    exact hPoly t (List.mem_filter.mpr ⟨ht, by simp [ho]⟩)
  · intro z p hz
    let g := faceFlatBumpSchwartz χ
    have hg : g (0 : Space3) = 1 := by
      change (χ 0 : ℂ) = 1
      rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le), Complex.ofReal_one]
    have hCubic := grazingCubicSymbol_extract χ hz g p 0 i j
    change symbolValue e g z p 0 = grazingCubicSymbol z p i j * g 0 at hCubic
    change launchSymbol (launchZero s) z p = _
    simpa only [hCubic, hg, mul_one] using hSymbol g z p 0
  · intro l hl y p z
    dsimp only
    simp only [Complex.ofReal_inv]
    change TensorExpression.physical e (fun x => a x * launchWave Z l y p base x) z =
      (l : ℂ)^(2*3) * launchEvaluate s Z l y p z
    exact congrFun (launchTerms_physical Z hZ base a ha hc l hl y p e) z

end QG.Scalar.Measurements.Stations
