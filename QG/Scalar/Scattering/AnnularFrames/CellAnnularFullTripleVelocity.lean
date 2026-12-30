import QG.Scalar.Scattering.AnnularFrames.CellAnnularParitySum
import QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityCutGlue

/-! The two scalar parity comparisons on the complete physical rest space. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.CellFrame QG.Scalar.Binding

open private parityScalar from QG.Scalar.Scattering.AnnularFrames.CellAnnularBodyParity
open private occupationScalarSignMap_involutive occupationScalarSign_rotate occupationScalarSign_mate
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularFullRestParity
open private mem_physicalTripleParity from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleRestRestriction
open private velocityMeasure_isometry velocityMeasure_neg from QG.Scalar.Scattering.AnnularFrames.CellAnnularInjectionSymmetry

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000

private abbrev tripleSign := occupationScalarSign 1

private theorem tripleSign_involutive : Function.Involutive tripleSign :=
  occupationScalarSignMap_involutive 1

private abbrev tripleParityPart := signPart tripleSign tripleSign_involutive
  physicalTripleParity mem_physicalTripleParity

private abbrev tripleParitySum := signSumEquiv tripleSign tripleSign_involutive
  physicalTripleParity mem_physicalTripleParity

private abbrev fullParityLpSum := signLpSumEquiv fullRestSign fullRestSign_involutive
  fullRestParity mem_fullRestParity velocityMeasure

/-- Both parities in the original three-particle rest space, mapped onto the
uncut velocity measure with all occupations as coefficients. -/
def fullTripleVelocityUnitary : UnitRestOccupation 1 ≃ₗᵢ[ℂ] Lp UnitRestCoefficient 2 velocityMeasure :=
  (tripleParitySum.symm.trans (LinearIsometryEquiv.piLpCongrRight 2 physicalTripleVelocityUnitary)).trans
    fullParityLpSum

private theorem ae_fullTripleVelocityUnitary (f : UnitRestOccupation 1) :
    ∀ᵐ u ∂velocityMeasure, fullTripleVelocityUnitary f u =
      (physicalTripleVelocityUnitary true (tripleParityPart true f) u).val +
      (physicalTripleVelocityUnitary false (tripleParityPart false f) u).val := by
  let g := LinearIsometryEquiv.piLpCongrRight 2 physicalTripleVelocityUnitary (tripleParitySum.symm f)
  have h (b : Bool) : g.ofLp b = physicalTripleVelocityUnitary b (tripleParityPart b f) := by
    exact congrArg (physicalTripleVelocityUnitary b)
      (signSumEquiv_symm_part tripleSign tripleSign_involutive physicalTripleParity mem_physicalTripleParity b f)
  filter_upwards [ae_signLpSumEquiv fullRestSign fullRestSign_involutive fullRestParity
    mem_fullRestParity velocityMeasure g] with u hu
  change fullTripleVelocityUnitary f u = _ at hu
  rw [h true, h false] at hu
  exact hu

private theorem tripleParityPart_rotate (b : Bool) (g : VacancySO3) (f : UnitRestOccupation 1) :
    (tripleParityPart b (restOccupationRotation 1 g f)).val =
      restOccupationRotation 1 g (tripleParityPart b f).val := by
  rw [signPart_val, signPart_val, map_smul, map_add, map_smul, occupationScalarSign_rotate]

private theorem tripleParityPart_mate (b : Bool) (f : UnitRestOccupation 1) :
    (tripleParityPart b (restOccupationMate 1 f)).val =
      restOccupationMate 1 (tripleParityPart b f).val := by
  rw [signPart_val, signPart_val, map_smulₛₗ, map_add, map_smulₛₗ, occupationScalarSign_mate]
  rw [map_inv₀, map_ofNat]
  change _ = (2 : ℂ)⁻¹ • (restOccupationMate 1 f + (starRingEnd ℂ) (parityScalar b) •
    restOccupationMate 1 (occupationScalarSign 1 f))
  cases b <;> simp only [parityScalar, ite_true, Bool.false_eq_true, ite_false, map_one, map_neg]

private theorem tripleParityPart_sign (b : Bool) (f : UnitRestOccupation 1) :
    tripleParityPart b (tripleSign f) = parityScalar b • tripleParityPart b f := by
  apply Subtype.ext
  change (tripleParityPart b (tripleSign f)).val = parityScalar b • (tripleParityPart b f).val
  rw [signPart_val, signPart_val, tripleSign_involutive f]
  cases b <;> simp only [parityScalar, ite_true, Bool.false_eq_true, ite_false] <;> module

theorem ae_fullTripleVelocityUnitary_rotation (g : VacancySO3) (f : UnitRestOccupation 1) :
    ∀ᵐ u ∂velocityMeasure, fullTripleVelocityUnitary (restOccupationRotation 1 g f) u =
      fullRestRotation g (fullTripleVelocityUnitary f ((tripleMatrixRotation g⁻¹).val u)) := by
  have hR := (velocityMeasure_isometry (tripleMatrixRotation g⁻¹).val).quasiMeasurePreserving
  have h (b : Bool) := ae_physicalTripleVelocityUnitary_rotation b g (tripleParityPart b f)
    (tripleParityPart b (restOccupationRotation 1 g f)) (tripleParityPart_rotate b g f)
  filter_upwards [ae_fullTripleVelocityUnitary (restOccupationRotation 1 g f),
    hR.ae (ae_fullTripleVelocityUnitary f), h true, h false] with u hu hf ht hg
  change fullTripleVelocityUnitary f ((tripleMatrixRotation g⁻¹).val u) = _ at hf
  rw [hu, hf, ht, hg, map_add, fullRestParityRotation_apply, fullRestParityRotation_apply]

theorem ae_fullTripleVelocityUnitary_mate (f : UnitRestOccupation 1) :
    ∀ᵐ u ∂velocityMeasure, fullTripleVelocityUnitary (restOccupationMate 1 f) u =
      fullRestMate (fullTripleVelocityUnitary f (-u)) := by
  have h (b : Bool) := ae_physicalTripleVelocityUnitary_mate b (tripleParityPart b f)
    (tripleParityPart b (restOccupationMate 1 f)) (tripleParityPart_mate b f)
  filter_upwards [ae_fullTripleVelocityUnitary (restOccupationMate 1 f),
    velocityMeasure_neg.quasiMeasurePreserving.ae (ae_fullTripleVelocityUnitary f), h true, h false]
    with u hu hf ht hg
  change fullTripleVelocityUnitary f (-u) = _ at hf
  rw [hu, hf, ht, hg, map_add, fullRestParityMate_apply, fullRestParityMate_apply]

theorem ae_fullTripleVelocityUnitary_sign (f : UnitRestOccupation 1) :
    ∀ᵐ u ∂velocityMeasure, fullTripleVelocityUnitary (tripleSign f) u =
      fullRestSign (fullTripleVelocityUnitary f u) := by
  have h (b : Bool) : ∀ᵐ u ∂velocityMeasure,
      (physicalTripleVelocityUnitary b (tripleParityPart b (tripleSign f)) u).val =
        fullRestSign (physicalTripleVelocityUnitary b (tripleParityPart b f) u).val := by
    rw [tripleParityPart_sign, map_smul]
    exact ae_signPart_smul fullRestSign fullRestParity mem_fullRestParity velocityMeasure b
      (physicalTripleVelocityUnitary b (tripleParityPart b f))
  filter_upwards [ae_fullTripleVelocityUnitary (tripleSign f), ae_fullTripleVelocityUnitary f, h true, h false]
    with u hu hf ht hg
  rw [hu, hf, ht, hg, map_add]

end QG.Scalar.Scattering.AnnularFrame
