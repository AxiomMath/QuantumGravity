import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSymbolExtract
import QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensorBank

/-! A finite normal form for the actual Cartesian differential expression
on the constant part of the bump. The subprincipal powers come only from
differentiating a smooth coefficient or using a lower-grade lift. -/

noncomputable section

open Filter Set
open scoped ContDiff SchwartzMap Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel
open private TensorExpression TensorExpression.eval TensorExpression.physical
  compactTensorExpression carrierPhase_partial carrierPhase_smooth from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor
open private symbolValue symbol_input symbol_add symbol_coefficient symbol_partial symbol_lift
  from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSymbolExtract
open private modulatedBump modulatedBump_smooth grazingRealModulatedBump_complex from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensorBank

open private complexify from QG.Boson.Labels.Fourier

set_option autoImplicit false

structure GrazingPlaneWaveTerm where
  coefficient : Space3 → ℂ
  smooth : ContDiff ℝ ∞ coefficient
  word : List Axis

def GrazingPlaneWaveTerm.multiplier (t : GrazingPlaneWaveTerm) (ξ : Space3) : ℂ :=
  (t.word.map fun i => Complex.I * (ξ i : ℂ)).prod

def grazingPlaneWavePolynomial (s : List GrazingPlaneWaveTerm) (y ξ : Space3) : ℂ :=
  (s.map fun t => t.coefficient y * t.multiplier ξ).sum

private def scale (a : Space3 → ℂ) (ha : ContDiff ℝ ∞ a) (t : GrazingPlaneWaveTerm) :
    GrazingPlaneWaveTerm :=
  ⟨fun x => a x * t.coefficient x, ha.mul t.smooth, t.word⟩

private def prepend (i : Axis) (t : GrazingPlaneWaveTerm) : GrazingPlaneWaveTerm :=
  ⟨t.coefficient, t.smooth, i :: t.word⟩

private def differentiateCoefficient (i : Axis) (t : GrazingPlaneWaveTerm) : GrazingPlaneWaveTerm :=
  ⟨fun x => fderiv ℝ t.coefficient x (axis i),
    (t.smooth.fderiv_right (by simp)).clm_apply contDiff_const, t.word⟩

@[simp] private theorem polynomial_append (s t : List GrazingPlaneWaveTerm) (y ξ : Space3) :
    grazingPlaneWavePolynomial (s ++ t) y ξ =
      grazingPlaneWavePolynomial s y ξ + grazingPlaneWavePolynomial t y ξ := by
  simp [grazingPlaneWavePolynomial]

private theorem polynomial_scale (s : List GrazingPlaneWaveTerm) (a : Space3 → ℂ)
    (ha : ContDiff ℝ ∞ a) (y ξ : Space3) :
    grazingPlaneWavePolynomial (s.map (scale a ha)) y ξ = a y * grazingPlaneWavePolynomial s y ξ := by
  induction s with
  | nil => simp [grazingPlaneWavePolynomial]
  | cons t s ih =>
    simpa only [List.map_cons, grazingPlaneWavePolynomial, List.sum_cons, scale, GrazingPlaneWaveTerm.multiplier, ← mul_assoc,
      mul_add] using congrArg (fun q => a y * t.coefficient y * t.multiplier ξ + q) ih

private theorem polynomial_prepend (s : List GrazingPlaneWaveTerm) (i : Axis) (y ξ : Space3) :
    grazingPlaneWavePolynomial (s.map (prepend i)) y ξ =
      (Complex.I * (ξ i : ℂ)) * grazingPlaneWavePolynomial s y ξ := by
  induction s with
  | nil => simp [grazingPlaneWavePolynomial]
  | cons t s ih =>
    change t.coefficient y * ((Complex.I * (ξ i : ℂ)) * t.multiplier ξ) +
      grazingPlaneWavePolynomial (s.map (prepend i)) y ξ =
      (Complex.I * (ξ i : ℂ)) * (t.coefficient y * t.multiplier ξ + grazingPlaneWavePolynomial s y ξ)
    rw [ih]
    ring

private theorem polynomial_smooth (s : List GrazingPlaneWaveTerm) (ξ : Space3) :
    ContDiff ℝ ∞ (fun y => grazingPlaneWavePolynomial s y ξ) := by
  induction s with
  | nil => exact contDiff_const
  | cons t s ih =>
    exact (t.smooth.mul contDiff_const).add ih

private theorem polynomial_partial (s : List GrazingPlaneWaveTerm) (i : Axis) (y ξ : Space3) :
    fderiv ℝ (fun x => grazingPlaneWavePolynomial s x ξ) y (axis i) =
      grazingPlaneWavePolynomial (s.map (differentiateCoefficient i)) y ξ := by
  induction s with
  | nil => simp [grazingPlaneWavePolynomial]
  | cons t s ih =>
    change fderiv ℝ (fun x => t.coefficient x * t.multiplier ξ + grazingPlaneWavePolynomial s x ξ)
      y (axis i) = (fderiv ℝ t.coefficient y (axis i)) * t.multiplier ξ +
        grazingPlaneWavePolynomial (s.map (differentiateCoefficient i)) y ξ
    have h₁ : DifferentiableAt ℝ t.coefficient y := t.smooth.differentiable (by simp) y
    have h₂ : DifferentiableAt ℝ (fun x => grazingPlaneWavePolynomial s x ξ) y :=
      (polynomial_smooth s ξ).differentiable (by simp) y
    have hprod := h₁.hasFDerivAt.mul_const (t.multiplier ξ)
    have hsum : HasFDerivAt
        (fun x => t.coefficient x * t.multiplier ξ + grazingPlaneWavePolynomial s x ξ)
        (t.multiplier ξ • fderiv ℝ t.coefficient y +
          fderiv ℝ (fun x => grazingPlaneWavePolynomial s x ξ) y) y :=
      hprod.add h₂.hasFDerivAt
    rw [hsum.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, mul_comm (t.multiplier ξ), ih]

private theorem eval_normal_form {n : ℕ} (e : TensorExpression n) :
    ∃ top low : List GrazingPlaneWaveTerm,
      (∀ t ∈ top, t.word.length = n) ∧
      (∀ t ∈ low, t.word.length < n) ∧
      (∀ y ξ, TensorExpression.physical e (grazingCarrierPhase ξ) y =
        grazingCarrierPhase ξ y * (grazingPlaneWavePolynomial top y ξ + grazingPlaneWavePolynomial low y ξ)) ∧
      (∀ b y ξ x, symbolValue e b y ξ x = grazingPlaneWavePolynomial top y ξ * b x) := by
  induction e with
  | input =>
    refine ⟨[⟨fun _ => 1, contDiff_const, []⟩], [], ?_, by simp, ?_, ?_⟩
    · simp
    · intro y ξ
      simp [TensorExpression.physical, TensorExpression.eval, grazingPlaneWavePolynomial,
        GrazingPlaneWaveTerm.multiplier]
    · intro b y ξ x
      simp [symbol_input, grazingPlaneWavePolynomial, GrazingPlaneWaveTerm.multiplier]
  | add e f he hf =>
    obtain ⟨p, q, hp, hq, he, hse⟩ := he
    obtain ⟨r, s, hr, hs, hf, hsf⟩ := hf
    refine ⟨p ++ r, q ++ s, ?_, ?_, ?_, ?_⟩
    · intro t ht
      exact (List.mem_append.mp ht).elim (hp t) (hr t)
    · intro t ht
      exact (List.mem_append.mp ht).elim (hq t) (hs t)
    · intro y ξ
      change TensorExpression.physical e _ y + TensorExpression.physical f _ y = _
      rw [he, hf, polynomial_append, polynomial_append]
      ring
    · intro b y ξ x
      rw [symbol_add, hse, hsf, polynomial_append, add_mul]
  | coefficient a ha e he =>
    obtain ⟨p, q, hp, hq, he, hse⟩ := he
    let aC : Space3 → ℂ := fun y => (a y : ℂ)
    let haC : ContDiff ℝ ∞ aC := Complex.ofRealCLM.contDiff.comp ha
    refine ⟨p.map (scale aC haC), q.map (scale aC haC), ?_, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact hp u hu
    · intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact hq u hu
    · intro y ξ
      change (a y : ℂ) * TensorExpression.physical e _ y = _
      rw [he, polynomial_scale, polynomial_scale]
      simp only [aC]
      ring
    · intro b y ξ x
      rw [symbol_coefficient, hse, polynomial_scale, mul_assoc]
  | lift e he =>
    obtain ⟨p, q, hp, hq, he, _⟩ := he
    refine ⟨[], p ++ q, by simp, ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · rw [hp t ht]
        omega
      · exact (hq t ht).trans (by omega)
    · intro y ξ
      change ((1 : ℝ) : ℂ) * TensorExpression.physical e _ y = _
      rw [he, polynomial_append]
      simp [grazingPlaneWavePolynomial]
    · intro b y ξ x
      simp [symbol_lift, grazingPlaneWavePolynomial]
  | differentiate i e he =>
    obtain ⟨p, q, hp, hq, he, hse⟩ := he
    refine ⟨p.map (prepend i), (p ++ q).map (differentiateCoefficient i) ++ q.map (prepend i), ?_, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      change u.word.length + 1 = _
      rw [hp u hu]
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        change u.word.length < _
        rcases List.mem_append.mp hu with hu | hu
        · rw [hp u hu]
          omega
        · exact (hq u hu).trans (by omega)
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        change u.word.length + 1 < _
        exact Nat.succ_lt_succ (hq u hu)
    · intro y ξ
      change fderiv ℝ (TensorExpression.physical e (grazingCarrierPhase ξ)) y (axis i) = _
      have hAll : TensorExpression.physical e (grazingCarrierPhase ξ) =
          fun v => grazingCarrierPhase ξ v * grazingPlaneWavePolynomial (p ++ q) v ξ := by
        funext v
        rw [he, polynomial_append]
      have hWavePartial : fderiv ℝ (grazingCarrierPhase ξ) y (axis i) =
          grazingCarrierPhase ξ y * (Complex.I * (ξ i : ℂ)) := by
        simpa using carrierPhase_partial 0 ξ y 1 i
      have hWave : DifferentiableAt ℝ (grazingCarrierPhase ξ) y :=
        (by simpa using carrierPhase_smooth 0 ξ 1 : ContDiff ℝ ∞ (grazingCarrierPhase ξ)).differentiable (by simp) y
      have hPoly := (polynomial_smooth (p ++ q) ξ).differentiable (by simp) y
      rw [hAll, fderiv_fun_mul hWave hPoly]
      simp only [add_apply, smul_apply, smul_eq_mul, hWavePartial]
      rw [polynomial_partial]
      simp only [polynomial_prepend, polynomial_append]
      ring
    · intro b y ξ x
      rw [symbol_partial, hse, polynomial_prepend, ← mul_assoc]

private theorem eval_local {n : ℕ} (e : TensorExpression n) {f g : Space3 → ℂ} {y : Space3}
    (h : f =ᶠ[𝓝 y] g) : TensorExpression.physical e f =ᶠ[𝓝 y] TensorExpression.physical e g := by
  induction e with
  | input => exact h
  | add e f he hf => exact he.add hf
  | coefficient a ha e he =>
    exact (Filter.EventuallyEq.rfl (f := fun x => (a x : ℂ))).mul he
  | lift e he => exact (Filter.EventuallyEq.rfl (f := fun _ : Space3 => ((1 : ℝ) : ℂ))).mul he
  | differentiate i e he =>
    have hOpen := Filter.Eventually.eventually_nhds he
    exact hOpen.mono fun x hx => congrArg (fun D : Space3 →L[ℝ] ℂ => D (axis i))
      (Filter.EventuallyEq.fderiv_eq hx)

/-- The same fixed list of smooth coefficients works at every carrier
and aperture centre. Each frequency monomial in the remainder has degree
at most two. The equality is local and needs only a unit bump near the point. -/
theorem grazingCartesianTensor_planeWave_remainder
    (χ : ContDiffBump (0 : Space3)) (i j : Axis) :
    ∃ low : List GrazingPlaneWaveTerm,
      (∀ t ∈ low, t.word.length < 3) ∧
      ∀ (b : 𝓢(Space3, ℂ)) (y ξ x : Space3) {u : Space3 → ℂ},
        χ.rOut ≤ ‖y‖ → b x = 1 → u =ᶠ[𝓝 y] grazingCarrierPhase ξ →
        grazingCartesianTensor χ i j u y =
          grazingCarrierPhase ξ y * (grazingCubicSymbol y ξ i j + grazingPlaneWavePolynomial low y ξ) := by
  let e := compactTensorExpression χ i j
  obtain ⟨top, low, _, hlow, hfull, hsymbol⟩ := eval_normal_form e
  refine ⟨low, hlow, ?_⟩
  intro b y ξ x u hy hb hu
  have hTop : grazingPlaneWavePolynomial top y ξ = grazingCubicSymbol y ξ i j := by
    have h1 := hsymbol b y ξ x
    have h2 := grazingCubicSymbol_extract χ hy b ξ x i j
    change symbolValue e b y ξ x = _ at h2
    rwa [h2, hb, mul_one, mul_one, eq_comm] at h1
  change TensorExpression.physical e u y = _
  rw [(eval_local e hu).eq_of_nhds, hfull, hTop]

def grazingSignedCarrier (ξ : Space3) (negative : Bool) : Space3 :=
  if negative then -ξ else ξ

/-- On the open part of the original cube the checked real bank is
exactly the two signed cubic waves plus fixed degree-at-most-two terms. -/
theorem grazingRawRealTensorComponent_on_unit
    (χ : ContDiffBump (0 : Space3)) (i j : Axis) :
    ∃ low : List GrazingPlaneWaveTerm,
      (∀ t ∈ low, t.word.length < 3) ∧
      ∀ (b : Test) (z ξ y : Space3) (d K w : ℝ) (sine : Bool),
        χ.rOut ≤ ‖y‖ → (fun x => b (d⁻¹ • (x - z))) =ᶠ[𝓝 y] (fun _ => 1) →
        grazingRawRealTensorComponent χ i j b z ξ d K w sine y =
          (((d * Real.sqrt d)⁻¹ : ℝ) : ℂ) * ((w⁻¹ : ℝ) : ℂ) * (((K ^ 3)⁻¹ : ℝ) : ℂ) *
            ∑ s : Bool, grazingPhaseCoefficient sine s * grazingCarrierPhase (grazingSignedCarrier ξ s) y *
              (grazingCubicSymbol y (grazingSignedCarrier ξ s) i j +
                grazingPlaneWavePolynomial low y (grazingSignedCarrier ξ s)) := by
  obtain ⟨low, hlow, hEval⟩ := grazingCartesianTensor_planeWave_remainder χ i j
  refine ⟨low, hlow, ?_⟩
  intro b z ξ y d K w sine hy hb
  have hMod (v : Space3) : modulatedBump b z v d =ᶠ[𝓝 y] grazingCarrierPhase v := by
    filter_upwards [hb] with x hx
    change grazingCarrierPhase v x * (b (d⁻¹ • (x - z)) : ℂ) = _
    rw [hx, Complex.ofReal_one, mul_one]
  have hOne : complexify b (d⁻¹ • (y - z)) = 1 := by
    change (b (d⁻¹ • (y - z)) : ℂ) = 1
    rw [hb.eq_of_nhds, Complex.ofReal_one]
  have hTensor (v : Space3) := hEval (complexify b) y v (d⁻¹ • (y - z)) hy hOne (hMod v)
  rw [grazingRawRealTensorComponent, grazingRealModulatedBump_complex,
    grazingCartesianTensor_linear χ i j (modulatedBump_smooth b z ξ d)
      (modulatedBump_smooth b z (-ξ) d)]
  dsimp only
  rw [hTensor ξ, hTensor (-ξ)]
  simp only [Fintype.sum_bool, grazingSignedCarrier, Bool.false_eq_true, ↓reduceIte]
  ring


end QG.Scalar.Laboratory.NativePilotAdmission
