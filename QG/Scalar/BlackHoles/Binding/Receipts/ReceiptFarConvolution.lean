import QG.Canonical.RadialDelay
import Mathlib.Analysis.Fourier.Convolution

/-! Convolution operator bounds for the separated far-row Fourier expansion. -/

noncomputable section

open MeasureTheory Filter
open scoped FourierTransform SchwartzMap Topology

namespace QG.Scalar.Binding.ReceiptFarConvolution

open QG.ScalarModel QG.Recognition
open private lpMultiplier from QG.Canonical.RadialDelay

abbrev WaveLp := Lp ℂ 2 (volume : Measure Space3)

private abbrev fourier := Lp.fourierTransformₗᵢ Space3 ℂ

private def scaledSymbol (f : 𝓢(Space3, ℂ)) (C : ℝ) (k : Space3) : ℂ :=
  (C : ℂ)⁻¹ * (𝓕 f) k

private theorem scaledSymbol_bound (f : 𝓢(Space3, ℂ)) {C : ℝ} (hC : 0 < C)
    (hf : ∀ k, ‖(𝓕 f) k‖ ≤ C) (k : Space3) : ‖scaledSymbol f C k‖ ≤ 1 := by
  rw [scaledSymbol, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hC.le,
    inv_mul_eq_div]
  exact (div_le_one hC).mpr (hf k)

private theorem scaledSymbol_borel (f : 𝓢(Space3, ℂ)) {C : ℝ} (hC : 0 < C)
    (hf : ∀ k, ‖(𝓕 f) k‖ ≤ C) : IsBoundedBorel (scaledSymbol f C) :=
  ⟨measurable_const.mul (𝓕 f).continuous.measurable,
    ⟨1, scaledSymbol_bound f hC hf⟩⟩

/-- Convolution by a marked Schwartz wave on the original Lebesgue L² space.
The bound uses the supremum of its spatial Fourier transform. -/
def convolutionOp (f : 𝓢(Space3, ℂ)) {C : ℝ} (hC : 0 < C)
    (hf : ∀ k, ‖(𝓕 f) k‖ ≤ C) : WaveLp →L[ℂ] WaveLp :=
  (C : ℂ) • fourier.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lpMultiplier (scaledSymbol f C) (scaledSymbol_borel f hC hf)
      (scaledSymbol_bound f hC hf)).comp fourier.toContinuousLinearEquiv.toContinuousLinearMap)

private theorem fourier_convolutionOp_ae (f : 𝓢(Space3, ℂ)) {C : ℝ} (hC : 0 < C)
    (hf : ∀ k, ‖(𝓕 f) k‖ ≤ C) (v : WaveLp) :
    ⇑(fourier (convolutionOp f hC hf v)) =ᵐ[volume] fun k => (𝓕 f) k * fourier v k := by
  have he : fourier (convolutionOp f hC hf v) =
      (C : ℂ) • sqRep volume (scaledSymbol f C * ⇑(fourier v)) := by
    change fourier ((C : ℂ) • fourier.symm
      (sqRep volume (scaledSymbol f C * ⇑(fourier v)))) = _
    rw [map_smul, fourier.apply_symm_apply]
  rw [he]
  filter_upwards [Lp.coeFn_smul (C : ℂ) (sqRep volume (scaledSymbol f C * ⇑(fourier v))),
    sqCoe (bbTimes (scaledSymbol_borel f hC hf) (Lp.memLp (fourier v)))] with k h₁ h₂
  rw [h₁]
  change (C : ℂ) * (sqRep volume (scaledSymbol f C * ⇑(fourier v))) k = _
  rw [h₂, Pi.mul_apply, scaledSymbol]
  have hc : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

theorem convolutionOp_norm_le (f : 𝓢(Space3, ℂ)) {C : ℝ} (hC : 0 < C)
    (hf : ∀ k, ‖(𝓕 f) k‖ ≤ C) : ‖convolutionOp f hC hf‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC.le
  intro v
  rw [← fourier.norm_map (convolutionOp f hC hf v), ← fourier.norm_map v]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [fourier_convolutionOp_ae f hC hf v] with k hk
  change ‖fourier (convolutionOp f hC hf v) k‖ ≤ C * ‖fourier v k‖
  rw [hk, norm_mul]
  exact mul_le_mul_of_nonneg_right (hf k) (norm_nonneg _)

/-- The operator uses exactly the convolution kernel on Schwartz inputs. -/
theorem convolutionOp_schwartz (f g : 𝓢(Space3, ℂ)) {C : ℝ} (hC : 0 < C)
    (hf : ∀ k, ‖(𝓕 f) k‖ ≤ C) :
    convolutionOp f hC hf (g.toLp 2) =
      (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g).toLp 2 := by
  apply fourier.injective
  apply Lp.ext
  have he (g : 𝓢(Space3, ℂ)) : fourier (g.toLp 2) = (𝓕 g).toLp 2 := SchwartzMap.toLp_fourier_eq g
  rw [he, SchwartzMap.fourier_convolution]
  filter_upwards [fourier_convolutionOp_ae f hC hf (g.toLp 2),
    SchwartzMap.coeFn_toLp (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (𝓕 f) (𝓕 g)) 2,
    SchwartzMap.coeFn_toLp (𝓕 g) 2] with k h₁ h₂ h₃
  rw [h₁, h₂, he g, h₃]
  rfl

/-- The smooth separated symbol may be summed in operator norm.
Any passive translations and reflections on the two coordinates preserve
the bound. -/
theorem convolution_series_norm_le (f : 𝓢(Space3, ℂ)) {C : ℝ} (hC : 0 < C)
    (hf : ∀ k, ‖(𝓕 f) k‖ ≤ C) {ι : Type*}
    (a : ι → ℂ) (ha : Summable (fun i => ‖a i‖))
    (U V : ι → WaveLp ≃ₗᵢ[ℂ] WaveLp) :
    let K (i : ι) := a i • (U i).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((convolutionOp f hC hf).comp (V i).toContinuousLinearEquiv.toContinuousLinearMap)
    Summable K ∧ ‖∑' i, K i‖ ≤ C * ∑' i, ‖a i‖ := by
  dsimp only
  let B := convolutionOp f hC hf
  let K (i : ι) := a i • (U i).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (B.comp (V i).toContinuousLinearEquiv.toContinuousLinearMap)
  have hbound (i : ι) : ‖K i‖ ≤ C * ‖a i‖ := by
    rw [show ‖K i‖ = ‖a i‖ * ‖(U i).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (B.comp (V i).toContinuousLinearEquiv.toContinuousLinearMap)‖ from norm_smul _ _,
      mul_comm C]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply ContinuousLinearMap.opNorm_le_bound _ hC.le
    intro v
    change ‖U i (B (V i v))‖ ≤ C * ‖v‖
    rw [(U i).norm_map, ← (V i).norm_map v]
    exact B.le_of_opNorm_le (convolutionOp_norm_le f hC hf) _
  have hsum : Summable (fun i => C * ‖a i‖) := ha.mul_left C
  have hsum' : Summable (fun i => ‖K i‖) := hsum.of_nonneg_of_le
    (fun _ => norm_nonneg _) hbound
  refine ⟨hsum'.of_norm, (norm_tsum_le_tsum_norm hsum').trans ?_⟩
  rw [← tsum_mul_left]
  exact hsum'.tsum_le_tsum hbound hsum

end QG.Scalar.Binding.ReceiptFarConvolution
