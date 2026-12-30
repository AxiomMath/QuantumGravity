import QG.Scalar.BlackHoles.Records.Release.OldRegisterDistanceSymbol
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.Holder

/-! Full-line radial filtering with a Hilbert-valued angular fibre. -/

noncomputable section
open Filter MeasureTheory
open scoped FourierTransform ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Records.OldRegister

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Symbol

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
  (hf : MemLp f ∞ μ)

def legMultiply : Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  (ContinuousLinearMap.lsmul ℂ ℂ (E := H)).holderL μ ∞ 2 2 (hf.toLp f)

theorem legMultiply_ae (u : Lp H 2 μ) :
    ⇑(legMultiply hf u) =ᵐ[μ] fun x => f x • u x := by
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ (E := H)).coeFn_holder (r := 2)
    (hf.toLp f) u,hf.coeFn_toLp] with x hx hf'
  exact hx.trans (congrArg (fun z : ℂ => z • u x) hf')

theorem legMultiply_norm {K : ℝ} (hK : 0 ≤ K) (hb : ∀ x, ‖f x‖ ≤ K) :
    ‖legMultiply (H := H) hf‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun u =>
    Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [legMultiply_ae hf u] with x hx
  rw [hx,norm_smul]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

theorem legMultiply_symmetric (hr : ∀ x, conj (f x) = f x) :
    (legMultiply (H := H) hf).IsSymmetric := by
  intro u v
  change ⟪legMultiply hf u,v⟫_ℂ = ⟪u,legMultiply hf v⟫_ℂ
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [legMultiply_ae hf u,legMultiply_ae hf v] with x hu hv
  rw [hu,hv,inner_smul_left,inner_smul_right,hr]

end Symbol

variable [CompleteSpace H] {R : ℝ} (hR : 0 < R)

include hR in
theorem distanceSymbol_memLp : MemLp (distanceSymbol R) ∞ volume :=
  memLp_top_of_bound (distanceSymbol_continuous hR).aestronglyMeasurable 1
    (ae_of_all _ (distanceSymbol_norm hR))

/-- Keep the entire radial output, including negative radial frequencies. -/
def distanceFilter : Lp H 2 (volume : Measure ℝ) →L[ℂ] Lp H 2 (volume : Measure ℝ) :=
  let J := (Lp.fourierTransformₗᵢ ℝ H).toContinuousLinearEquiv
  J.symm.toContinuousLinearMap ∘L legMultiply (distanceSymbol_memLp hR) ∘L J.toContinuousLinearMap

theorem distanceFilter_fourier (u : Lp H 2 (volume : Measure ℝ)) :
    𝓕 (distanceFilter hR u) = legMultiply (distanceSymbol_memLp hR) (𝓕 u) :=
  (Lp.fourierTransformₗᵢ ℝ H).apply_symm_apply _

theorem distanceFilter_ae (u : Lp H 2 (volume : Measure ℝ)) :
    ⇑(𝓕 (distanceFilter hR u) : Lp H 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ => distanceSymbol R ξ • (𝓕 u : Lp H 2 (volume : Measure ℝ)) ξ := by
  rw [distanceFilter_fourier]
  exact legMultiply_ae _ _

theorem distanceFilter_norm : ‖distanceFilter (H := H) hR‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [← Lp.norm_fourier_eq (distanceFilter hR u),distanceFilter_fourier]
  exact (ContinuousLinearMap.le_of_opNorm_le _
    (legMultiply_norm _ zero_le_one (distanceSymbol_norm hR)) _).trans_eq (by
      rw [Lp.norm_fourier_eq])

theorem distanceFilter_symmetric : (distanceFilter (H := H) hR).IsSymmetric := by
  intro u v
  change ⟪distanceFilter hR u,v⟫_ℂ = ⟪u,distanceFilter hR v⟫_ℂ
  rw [← Lp.inner_fourier_eq,← Lp.inner_fourier_eq u (distanceFilter hR v),
    distanceFilter_fourier,distanceFilter_fourier]
  exact legMultiply_symmetric (distanceSymbol_memLp hR) (distanceSymbol_real hR) _ _

end QG.Scalar.Records.OldRegister
