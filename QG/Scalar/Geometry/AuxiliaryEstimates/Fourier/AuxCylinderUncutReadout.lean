import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderL1Readout
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Pointwise time differentiation for the uncut cylindrical limit. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- Taking the pointwise Fourier trace commutes with the cutoff limit in
both the state and its time derivative at every interior date. -/
theorem hasDerivAt_evalMode_of_uniform_cutoff {D : Set ℝ}
    {u v : ℕ → ℝ → CylinderL2} {U V : ℕ → ℝ → CylinderL1}
    {w z : ℝ → CylinderL1}
    (hU : TendstoUniformlyOn U w atTop D) (hV : TendstoUniformlyOn V z atTop D)
    (hFlow : ∀ᶠ n in atTop, ∀ t ∈ D, HasDerivAt (u n) (v n t) t)
    (hRep : ∀ᶠ n in atTop, ∀ t ∈ D,
      ⇑(U n t) =ᵐ[phaseFrequencyMeasure] ⇑(cylinderCut n (u n t)) ∧
      ⇑(V n t) =ᵐ[phaseFrequencyMeasure] ⇑(cylinderCut n (v n t)))
    (Q θ : ℝ) (x : Space3) {t : ℝ} (ht : t ∈ interior D) :
    HasDerivAt (fun τ => (cylinderL1Readout Q θ x (w τ)).re)
      (cylinderL1Readout Q θ x (z t)).re t := by
  let F : CylinderL1 →L[ℝ] ℝ := Complex.reCLM.comp ((cylinderL1Readout Q θ x).restrictScalars ℝ)
  have hUF := F.uniformContinuous.comp_tendstoUniformlyOn hU
  have hVF := F.uniformContinuous.comp_tendstoUniformlyOn hV
  refine hasDerivAt_of_tendstoUniformlyOn isOpen_interior (hVF.mono interior_subset) ?_
    (fun r hr => hUF.tendsto_at (interior_subset hr)) ht
  filter_upwards [hFlow, hRep] with n hn hRep r hr
  have hEq : ∀ s ∈ D, F (U n s) = (cylinderCutReadout n Q θ x (u n s)).re := by
    intro s hs
    change (cylinderL1Readout Q θ x (U n s)).re = _
    rw [cylinderL1Readout_apply, cylinderCutReadout_apply,
      evalMode_congr_ae Q θ x (cylinder_ae_section (hRep s hs).1)]
  have hEq' : F (V n r) = (cylinderCutReadout n Q θ x (v n r)).re := by
    change (cylinderL1Readout Q θ x (V n r)).re = _
    rw [cylinderL1Readout_apply, cylinderCutReadout_apply,
      evalMode_congr_ae Q θ x (cylinder_ae_section (hRep r (interior_subset hr)).2)]
  change HasDerivAt (fun s => F (U n s)) (F (V n r)) r
  rw [hEq']
  have hNear : ∀ᶠ s in nhds r, s ∈ D := mem_interior_iff_mem_nhds.mp hr
  exact (hasDerivAt_cylinderCutReadout n Q θ x (hn r (interior_subset hr))).congr_of_eventuallyEq
    (hNear.mono fun s hs => hEq s hs)

end QG.Scalar.Geometry.AuxiliaryPrice
