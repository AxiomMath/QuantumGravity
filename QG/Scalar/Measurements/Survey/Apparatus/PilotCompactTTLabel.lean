import QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTTIdentity
import QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalRawGram

/-! Literal real Schwartz entries and their support and Fourier reads. -/

noncomputable section

open Filter Set
open scoped ContDiff SchwartzMap Topology ComplexConjugate

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel Boson Boson.Labels
open private grazingRealModulatedBump_complex modulatedBump_smooth from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensorBank
open private TensorExpression TensorExpression.physical TensorExpression.eval
  TensorExpression.physical_smooth compactTensorExpression from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem fderiv_re {x : Space3} (f : Space3 → ℂ) (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y => (f y).re) x = Complex.reCLM.comp (fderiv ℝ f x) :=
  (Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

private theorem fderiv_im {x : Space3} (f : Space3 → ℂ) (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y => (f y).im) x = Complex.imCLM.comp (fderiv ℝ f x) :=
  (Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

private theorem physical_real {m : ℕ} (e : TensorExpression m) {u : Space3 → ℂ}
    (hu : ContDiff ℝ ∞ u) (hr : ∀ y, (u y).im = 0) :
    ∀ y, (TensorExpression.physical e u y).im = 0 := by
  induction e with
  | input => exact hr
  | add e f he hf =>
    intro y
    change (TensorExpression.physical e u y + TensorExpression.physical f u y).im = 0
    simp only [Complex.add_im, he y, hf y, add_zero]
  | coefficient a _ e he =>
    intro y
    change ((a y : ℂ) * TensorExpression.physical e u y).im = 0
    simp [Complex.mul_im, he y]
  | lift e he =>
    intro y
    change (((1 : ℝ) : ℂ) * TensorExpression.physical e u y).im = 0
    simpa using he y
  | differentiate i e he =>
    intro y
    change (fderiv ℝ (TensorExpression.physical e u) y (axis i)).im = 0
    have hs : (fun v => (TensorExpression.physical e u v).im) = fun _ => 0 := funext he
    have h := congrArg (fun D : Space3 →L[ℝ] ℝ => D (axis i))
      (fderiv_im (TensorExpression.physical e u) ((TensorExpression.physical_smooth e hu).differentiable (by simp) y))
    rw [hs, fderiv_const_apply, zero_apply, ContinuousLinearMap.comp_apply] at h
    exact h.symm

private theorem rawInput_smooth (b : Test) (z ξ : Space3) (d : ℝ) (sine : Bool) :
    ContDiff ℝ ∞ (fun y => (grazingRealModulatedBump b z ξ d sine y : ℂ)) := by
  rw [grazingRealModulatedBump_complex]
  exact (contDiff_const.mul (modulatedBump_smooth b z ξ d)).add
    (contDiff_const.mul (modulatedBump_smooth b z (-ξ) d))

theorem grazingRawRealTensorComponent_isReal
    (χ : ContDiffBump (0 : Space3)) (i j : Axis)
    (b : Test) (z ξ : Space3) (d K w : ℝ) (sine : Bool) (y : Space3) :
    ((grazingRawRealTensorComponent χ i j b z ξ d K w sine y).re : ℂ) =
      grazingRawRealTensorComponent χ i j b z ξ d K w sine y := by
  have h := physical_real (compactTensorExpression χ i j) (rawInput_smooth b z ξ d sine)
    (fun _ => Complex.ofReal_im _) y
  change (grazingCartesianTensor χ i j (fun y => (grazingRealModulatedBump b z ξ d sine y : ℂ)) y).im = 0 at h
  apply Complex.ext
  · rfl
  · rw [grazingRawRealTensorComponent, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    simp only [Complex.ofReal_im, Complex.mul_im, h, mul_zero, zero_mul, add_zero]

def grazingDilatedSupport (H : Set Space3) (z : Space3) (d : ℝ) : Set Space3 :=
  (fun y => z + d • y) '' H

theorem grazingDilatedSupport_compact {H : Set Space3} (hH : IsCompact H) (z : Space3) (d : ℝ) :
    IsCompact (grazingDilatedSupport H z d) :=
  hH.image (continuous_const.add (continuous_id.const_smul d))

private theorem rawInput_zero_off (b : Test) {H : Set Space3} (hb : ∀ y ∉ H, b y = 0)
    (z ξ : Space3) {d : ℝ} (hd : 0 < d) (sine : Bool) :
    ∀ y ∉ grazingDilatedSupport H z d, (grazingRealModulatedBump b z ξ d sine y : ℂ) = 0 := by
  intro y hy
  have hz : d⁻¹ • (y - z) ∉ H := by
    intro h
    apply hy
    refine ⟨_, h, ?_⟩
    change z + d • (d⁻¹ • (y - z)) = y
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul, add_sub_cancel]
  simp [grazingRealModulatedBump, hb _ hz]

private theorem raw_smooth (χ : ContDiffBump (0 : Space3)) (i j : Axis)
    (b : Test) (z ξ : Space3) (d K w : ℝ) (sine : Bool) :
    ContDiff ℝ ∞ (grazingRawRealTensorComponent χ i j b z ξ d K w sine) :=
  contDiff_const.mul (grazingCartesianTensor_smooth χ i j (rawInput_smooth b z ξ d sine))

private theorem raw_zero_off (χ : ContDiffBump (0 : Space3)) (i j : Axis)
    (b : Test) {H : Set Space3} (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0)
    (z ξ : Space3) {d : ℝ} (hd : 0 < d) (K w : ℝ) (sine : Bool) :
    ∀ y ∉ grazingDilatedSupport H z d, grazingRawRealTensorComponent χ i j b z ξ d K w sine y = 0 := by
  intro y hy
  simp [grazingRawRealTensorComponent,
    grazingCartesianTensor_zero_off χ i j (grazingDilatedSupport_compact hH z d).isClosed
      (rawInput_zero_off b hb z ξ hd sine) y hy]

def grazingLiteralTensorTest (χ : ContDiffBump (0 : Space3))
    (b : Test) {H : Set Space3} (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0)
    (z ξ : Space3) {d : ℝ} (hd : 0 < d) (K w : ℝ) (sine : Bool) : TensorTest :=
  fun i j => (HasCompactSupport.intro (grazingDilatedSupport_compact hH z d)
    (fun x hx => by
      change (grazingRawRealTensorComponent χ i j b z ξ d K w sine x).re = 0
      rw [raw_zero_off χ i j b hH hb z ξ hd K w sine x hx, Complex.zero_re])).toSchwartzMap
    (Complex.reCLM.contDiff.comp (raw_smooth χ i j b z ξ d K w sine))

private theorem literal_eq_raw (χ : ContDiffBump (0 : Space3))
    (b : Test) {H : Set Space3} (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0)
    (z ξ : Space3) {d : ℝ} (hd : 0 < d) (K w : ℝ) (sine : Bool) (i j : Axis) (x : Space3) :
    (grazingLiteralTensorTest χ b hH hb z ξ hd K w sine i j x : ℂ) =
      grazingRawRealTensorComponent χ i j b z ξ d K w sine x :=
  grazingRawRealTensorComponent_isReal χ i j b z ξ d K w sine x

private theorem raw_D_trace_div
    (χ : ContDiffBump (0 : Space3)) (b : Test) {H : Set Space3}
    (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0)
    (z ξ : Space3) {d : ℝ} (hd : 0 < d) (K w : ℝ) (sine : Bool)
    (hann : ∀ y ∈ grazingDilatedSupport H z d, χ.rOut < ‖y‖) (x : Space3) :
    (∀ i j, grazingRawRealTensorComponent χ i j b z ξ d K w sine x =
      grazingRawRealTensorComponent χ j i b z ξ d K w sine x) ∧
    (∑ i : Axis, grazingRawRealTensorComponent χ i i b z ξ d K w sine x) = 0 ∧
    ∀ j, ∑ i : Axis, grazingD i (grazingRawRealTensorComponent χ i j b z ξ d K w sine) x = 0 := by
  let raw := fun i j => grazingRawRealTensorComponent χ i j b z ξ d K w sine
  by_cases hx : x ∈ grazingDilatedSupport H z d
  · let u : Space3 → ℂ := fun y => (grazingRealModulatedBump b z ξ d sine y : ℂ)
    let s : ℂ := (((d * Real.sqrt d)⁻¹ : ℝ) : ℂ) * ((w⁻¹ : ℝ) : ℂ) * (((K ^ 3)⁻¹ : ℝ) : ℂ)
    have hu : ContDiff ℝ ∞ u := rawInput_smooth b z ξ d sine
    have he (i j : Axis) : raw i j =ᶠ[𝓝 x] fun y => s * grazingPolynomialTensor i j u y := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (hann x hx)] with y hy
      change s * grazingCartesianTensor χ i j u y = _
      rw [grazingCartesianTensor_eq_polynomial_on_annulus χ hu hy]
    have hd' (i j : Axis) :
        grazingD i (raw i j) x = s * grazingD i (grazingPolynomialTensor i j u) x := by
      rw [grazingD, (he i j).fderiv_eq]
      change grazingD i (fun y => s * grazingPolynomialTensor i j u y) x = _
      have hs : ContDiff ℝ ∞ (grazingPolynomialTensor i j u) := by
        unfold grazingPolynomialTensor
        fun_prop
      rw [grazingD_mul i contDiff_const hs, grazingD_const, mul_zero, add_zero]
    change (∀ i j, raw i j x = raw j i x) ∧ (∑ i : Axis, raw i i x) = 0 ∧ _
    refine ⟨fun i j => ?_, ?_, fun j => ?_⟩
    · rw [(he i j).eq_of_nhds, (he j i).eq_of_nhds, grazingPolynomialTensor_symm i j]
    · simp_rw [fun i => (he i i).eq_of_nhds, ← Finset.mul_sum, grazingPolynomialTensor_trace hu, mul_zero]
    · change (∑ i : Axis, grazingD i (raw i j) x) = 0
      simp_rw [hd', ← Finset.mul_sum, grazingPolynomialTensor_div hu, mul_zero]
  · have hz (i j : Axis) : raw i j =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(grazingDilatedSupport_compact hH z d).isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact raw_zero_off χ i j b hH hb z ξ hd K w sine y hy
    change (∀ i j, raw i j x = raw j i x) ∧ (∑ i : Axis, raw i i x) = 0 ∧ _
    refine ⟨fun i j => (hz i j).eq_of_nhds.trans (hz j i).eq_of_nhds.symm, ?_, fun j => ?_⟩
    · simp_rw [fun i => (hz i i).eq_of_nhds, Finset.sum_const_zero]
    · change (∑ i : Axis, grazingD i (raw i j) x) = 0
      apply Finset.sum_eq_zero
      intro i _
      rw [grazingD, (hz i j).fderiv_eq, fderiv_const_apply, zero_apply]

/-- The raw real Schwartz entries are themselves a TT label. The regularization of the
radial coefficients lies strictly outside the physical bump support. -/
def grazingLiteralTT (χ : ContDiffBump (0 : Space3))
    (b : Test) {H : Set Space3} (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0)
    (z ξ : Space3) {d : ℝ} (hd : 0 < d) (K w : ℝ) (sine : Bool)
    (hann : ∀ y ∈ grazingDilatedSupport H z d, χ.rOut < ‖y‖) : TT := by
  let T := grazingLiteralTensorTest χ b hH hb z ξ hd K w sine
  have hRaw := literal_eq_raw χ b hH hb z ξ hd K w sine
  have props := raw_D_trace_div χ b hH hb z ξ hd K w sine hann
  refine ⟨T, Submodule.subset_span ?_⟩
  refine ⟨fun i j => ?_, fun x => ?_, fun j x => ?_⟩
  · ext x
    apply Complex.ofReal_injective
    rw [hRaw, hRaw, (props x).1]
  · apply Complex.ofReal_injective
    change Complex.ofRealHom (∑ i : Axis, T i i x) = 0
    rw [map_sum]
    change (∑ i : Axis, (T i i x : ℂ)) = 0
    have h (i : Axis) : (T i i x : ℂ) =
        grazingRawRealTensorComponent χ i i b z ξ d K w sine x := hRaw i i x
    simp_rw [h, (props x).2.1]
  · have h (i : Axis) : partialD (T i j) i x =
        (grazingD i (grazingRawRealTensorComponent χ i j b z ξ d K w sine) x).re := by
      have he : (T i j : Space3 → ℝ) =
          fun y => (grazingRawRealTensorComponent χ i j b z ξ d K w sine y).re := rfl
      rw [partialD, he, fderiv_re _ ((raw_smooth χ i j b z ξ d K w sine).differentiable (by simp) x)]
      rfl
    simp_rw [h]
    rw [← Complex.re_sum, (props x).2.2 j, Complex.zero_re]

theorem grazingLiteralTT_component (χ : ContDiffBump (0 : Space3))
    (b : Test) {H : Set Space3} (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0)
    (z ξ : Space3) {d : ℝ} (hd : 0 < d) (K w : ℝ) (sine : Bool)
    (hann : ∀ y ∈ grazingDilatedSupport H z d, χ.rOut < ‖y‖) (i j : Axis) (x : Space3) :
    ((grazingLiteralTT χ b hH hb z ξ hd K w sine hann).val i j x : ℂ) =
      grazingRawRealTensorComponent χ i j b z ξ d K w sine x :=
  literal_eq_raw χ b hH hb z ξ hd K w sine i j x

theorem grazingLiteralTT_support (χ : ContDiffBump (0 : Space3))
    (b : Test) {H : Set Space3} (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0)
    (z ξ : Space3) {d : ℝ} (hd : 0 < d) (K w : ℝ) (sine : Bool)
    (hann : ∀ y ∈ grazingDilatedSupport H z d, χ.rOut < ‖y‖) (i j : Axis) :
    tsupport (((grazingLiteralTT χ b hH hb z ξ hd K w sine hann).val i j) : Space3 → ℝ) ⊆
      grazingDilatedSupport H z d := by
  apply closure_minimal _ (grazingDilatedSupport_compact hH z d).isClosed
  intro x hx
  by_contra h
  have hz := raw_zero_off χ i j b hH hb z ξ hd K w sine x h
  exact hx (Complex.ofReal_injective (by rw [grazingLiteralTT_component, hz, Complex.ofReal_zero]))

theorem grazingLiteralTT_fourier (χ : ContDiffBump (0 : Space3))
    (b : Test) {H : Set Space3} (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0)
    (z ξ : Space3) {d : ℝ} (hd : 0 < d) (K w : ℝ) (sine : Bool)
    (hann : ∀ y ∈ grazingDilatedSupport H z d, χ.rOut < ‖y‖) (i j : Axis) (k : Space3) :
    fourierSlice ((grazingLiteralTT χ b hH hb z ξ hd K w sine hann, 0) : Slice) k (tt i j) =
      transform (grazingLiteralTensorTest χ b hH hb z ξ hd K w sine i j) k := rfl

end QG.Scalar.Laboratory.NativePilotAdmission
