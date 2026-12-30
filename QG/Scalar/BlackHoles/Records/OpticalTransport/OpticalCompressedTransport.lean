import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalFourierCarrier
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalGeneratorForm
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticsCompression

/-! Exact strong differentiation after analysis in the installed aperture.
The finite generator of the spatial equation is the canonical spectral
transport operator. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open private opticsLp from QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalEnergy
open private opticalBplus_memLp opticalBplusLp opticsTransportLinear_form from
  QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalTransport

local notation "WaveL2" => (ℝ →₂[volume] ℂ)

variable {d : Mesh} {R : ℝ} {a : Aperture d R}

/-- The finite radial optics synthesized in distance rather than frequency. -/
def opticsSpatialSynthesis (O : Optics a) : (Dits O.n).E →ₗᵢ[ℂ] WaveL2 :=
  opticalFourierSynthesis.comp (opticsSynthesis O)

/-- Distance-space analysis in the same installed finite basis. -/
def opticsSpatialAnalysis (O : Optics a) : WaveL2 →L[ℂ] (Dits O.n).E :=
  (opticsSpatialSynthesis O).toContinuousLinearMap.adjoint

private theorem opticsSpatialAnalysis_inner (O : Optics a) (v : (Dits O.n).E) (f : WaveL2) :
    ⟪v, opticsSpatialAnalysis O f⟫_ℂ = ⟪opticsSpatialSynthesis O v, f⟫_ℂ :=
  (opticsSpatialSynthesis O).toContinuousLinearMap.adjoint_inner_right v f

theorem opticsSpatialSynthesis_ae (O : Optics a) (v : (Dits O.n).E) :
    (opticsSpatialSynthesis O v : Wave) =ᵐ[volume] Bplus (O.V v) := by
  change (opticalFourierSynthesis (radialLp (O.unit v v).2) : Wave) =ᵐ[volume] _
  rw [opticalFourierSynthesis_radial]
  exact (opticalBplus_memLp (O.unit v v).2).coeFn_toLp

theorem opticsSpatialAnalysis_frequency (O : Optics a) (f : WaveL2) :
    opticsSpatialAnalysis O (opticalFourierSynthesis f) = opticsAnalysis O f := by
  apply ext_inner_left ℂ
  intro v
  rw [opticsSpatialAnalysis_inner, opticsAnalysis_inner]
  exact opticalFourierSynthesis.inner_map_map _ _

/-- Actual finite coordinates of the uncut whole-line transported wave.
The same coefficients result from spatial and spectral analysis. -/
def opticalProjectedTransport (O : Optics a) (hR : 0 < R) {f : Wave} (hf : positiveBand f)
    (b : ℝ) : (Dits O.n).E :=
  opticsSpatialAnalysis O (opticalPullbackLp a hR hf b)

theorem opticalProjectedTransport_frequency (O : Optics a) (hR : 0 < R) {f : Wave}
    (hf : positiveBand f) (b : ℝ) :
    opticalProjectedTransport O hR hf b = opticsAnalysis O (opticalTransportSpectrumLp a hR b hf) := by
  unfold opticalProjectedTransport
  rw [← opticalFourierSynthesis_transport, opticsSpatialAnalysis_frequency]

/-- The finite coefficients have the derivative of the actual spatial
trajectory, analyzed in the original optics. -/
theorem opticalProjectedTransport_hasDerivAt (O : Optics a) (hR : 0 < R) {f : Wave}
    (hf : positiveBand f) (b : ℝ) :
    HasDerivAt (opticalProjectedTransport O hR hf)
      (opticsSpatialAnalysis O (opticalPullbackDerivativeLp a hR hf b)) b :=
  ((opticsSpatialAnalysis O).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt b
    (opticalPullbackLp_hasDerivAt a hR hf b)

/-- Compressing the spatial generator on a prepared aperture column
gives the actual canonical transport graph, including its sign. -/
theorem opticsSpatialAnalysis_transport_zero (O : Optics a) (hR : 0 < R) (v : (Dits O.n).E) :
    opticsSpatialAnalysis O (opticalPullbackDerivativeLp a hR (O.unit v v).2 0) =
      -Complex.I • opticsTransport O v := by
  have hi : Complex.I * (-Complex.I) = 1 := by linear_combination -Complex.I_sq
  apply ext_inner_left ℂ
  intro u
  rw [inner_smul_right, opticsSpatialAnalysis_inner]
  have ha := opticsSpatialSynthesis_ae O u
  have hb := opticalPullbackDerivativeLp_ae a hR (O.unit v v).2 0
  rw [aperturePullback_zero] at hb
  have he : ⟪opticsSpatialSynthesis O u, opticalPullbackDerivativeLp a hR (O.unit v v).2 0⟫_ℂ =
      ∫ x, conj (Bplus (O.V u) x) * apertureTransportVector a (Bplus (O.V v)) x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha, hb] with x hu hv
    rw [RCLike.inner_apply', hu, hv]
  rw [he]
  have hz := opticalTransport_zForm a hR (O.unit u u).2 (O.unit v v).2
  rw [← opticsTransportLinear_form O u v] at hz
  change Complex.I * (∫ x, conj (Bplus (O.V u) x) * apertureTransportVector a (Bplus (O.V v)) x) =
    ⟪u, opticsTransport O v⟫_ℂ at hz
  rw [← hz, ← mul_assoc, show -Complex.I * Complex.I = 1 by rw [mul_comm]; exact hi, one_mul]

end QG.Scalar.Records
