import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledCutJet

/-! The exact projected commutators read the unprojected Fourier
Leibniz differences on the cutoff set. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Convolution

namespace QG.Scalar.Geometry.AuxiliaryPrice

private local instance rescaledCutSFinite : SFinite phaseFrequencyMeasure := by
  unfold phaseFrequencyMeasure
  infer_instance

private local instance rescaledCutRightInvariant : phaseFrequencyMeasure.IsAddRightInvariant := by
  unfold phaseFrequencyMeasure
  infer_instance

theorem cylinderRescaledCutJet_ae_of_projected (ε : ℝ) {d : ℕ} (I : Fin d → Option Index) (n : ℕ)
    (v : CylinderL2) (hv : cylinderCut n v = v) :
    ⇑(cylinderRescaledCutJet ε I n v) =ᵐ[phaseFrequencyMeasure]
      fun p => cylinderEnvelopeDifferentiated ε I (fun l ξ => v (l,ξ)) p.1 p.2 := by
  filter_upwards [cylinderRescaledCutJet_ae ε I n v,cylinderCut_ae n v] with p hJ hp
  change (cylinderCut n v) p = _ at hp
  rw [hv] at hp
  rw [hJ]
  by_cases hn : p ∈ cylinderCutSet n
  · rw [indicator_of_mem hn]
  · rw [indicator_of_notMem hn] at hp ⊢
    simp [cylinderEnvelopeDifferentiated,hp]

/-- Each actual matrix commutator is precisely a Fourier cutoff of the
full scale-adjusted Fourier Leibniz difference. -/
theorem cylinderRescaledCutJet_commutator_ae (ε : ℝ) {d : ℕ} (I : Fin d → Option Index) (n : ℕ)
    (a : CylinderL1) (v : CylinderL2) (hv : cylinderCut n v = v) :
    let J := cylinderRescaledCutJet ε I n
    let P := cylinderCut n
    let D (f : PhaseFrequency → ℂ) (p : PhaseFrequency) :=
      cylinderEnvelopeDifferentiated ε I (fun l ξ => f (l,ξ)) p.1 p.2
    ⇑(J (P (cylinderConvolution a v)) - P (cylinderConvolution a (J v)) : CylinderL2) =ᵐ[phaseFrequencyMeasure]
      (cylinderCutSet n).indicator (D (cylinderConvolutionRaw a v) -
        cylinderConvolutionRaw a (D v)) := by
  intro J P D
  let A := cylinderConvolution a
  have hAJ : ⇑(A (J v)) =ᵐ[phaseFrequencyMeasure] cylinderConvolutionRaw a (D v) :=
    (cylinderConvolution_ae a (J v)).trans (EventuallyEq.of_eq
      (convolution_congr _ EventuallyEq.rfl (cylinderRescaledCutJet_ae_of_projected ε I n v hv)))
  filter_upwards [Lp.coeFn_sub (J (P (A v))) (P (A (J v))), cylinderRescaledCutJet_ae ε I n (P (A v)),
    cylinderCut_ae n (A v),cylinderCut_ae n (A (J v)),cylinderConvolution_ae a v,hAJ]
    with p hSub hJ hP hLead hA hComm
  change (J (P (A v)) - P (A (J v))) p = _
  change (P (A v)) p = _ at hP
  change (A v) p = _ at hA
  rw [hSub,Pi.sub_apply,hJ,hLead]
  by_cases hp : p ∈ cylinderCutSet n
  · simp only [indicator_of_mem hp,Pi.sub_apply,cylinderEnvelopeDifferentiated,D,hP,hA,hComm]
  · simp only [indicator_of_notMem hp,sub_zero]

end QG.Scalar.Geometry.AuxiliaryPrice
