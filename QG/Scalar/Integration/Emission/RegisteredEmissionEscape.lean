import QG.Scalar.BlackHoles.Microscopic.Emission.RadialEmissionFactor
import QG.Scalar.Scattering.Transport.FieldEmissionProfile
import QG.Scalar.Scattering.Transport.FieldVacancySum
import QG.Scalar.Scattering.Shifts.FieldShiftCompletion

/-! Scalar cut actions for the physical radial banks and the emission factor. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH Scattering
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs physicalLevels physicalLevel_reads
  physicalLevel_radial profiles physicalIntertwining factorUnitary)
open private full_source_sum from QG.Scalar.BlackHoles.Microscopic.Emission.RadialEmissionFactor

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {c : Constants} {x : Realized c}

/-- Each physical radial bank has a cut action on the sum of all its depths. -/
theorem physicalRadialCut (S : PhysicalSources x) (out : Bool) :
    FieldCutAction x
      (fieldCutLevelSum (fun a : ℕ × ℕ => (physicalLevels S out).level a.1 a.2)) := by
  intro v hv
  let P (a : ℕ × ℕ) := (physicalLevels S out).level a.1 a.2
  let V (a : ℕ × ℕ) := QG.Scalar.Microscopic.EmissionBanks.depthPatch x (out, a.2) a.1
  have hApart : Pairwise fun a b => (V a).apart (V b) := by
    rintro ⟨d, j⟩ ⟨e, k⟩ hne
    exact QG.Scalar.Microscopic.EmissionBanks.depthApart x (i := ((out, j), d)) (j := ((out, k), e))
      (fun h => hne (Prod.ext (congrArg Prod.snd h) (congrArg (fun key => key.1.2) h)))
  refine FieldCutSequence.of_vacancies V hApart
    (fun j => fieldCutLevelSum_hasSum P (fun a => (physicalLevels S out).projection a.1 a.2)
      (physicalLevels S out).apart (v j))
    (fieldCut_bound_op (fieldCutLevelSum P) hv)
    (fun a j => physicalLevel_reads S out a.1 a.2 (v j)) ?_
  intro a
  exact FieldCutSequence.of_emissionProfile (V a) (profiles (out, a.2))
    (fieldCut_bound_op (P a) hv) (fun j => physicalLevel_reads S out a.1 a.2 (v j))
    (fun j => physicalLevel_radial S out a.1 a.2 (v j))

/-- The admitted source sum, together with the two physical radial banks,
supplies the cut action of the completed emission displacement. -/
theorem factorCut_of_admitted {S : PhysicalSources x} (E : FactorInputs S)
    (hAdmitted : FieldCutAction x
      (fieldCutLevelSum (fun a : ℕ × ℕ => E.source.level a.1 (a.2, true)))) :
    FieldCutAction x (unitaryOp (factorUnitary E) - 1) := by
  have hDefect : FieldCutAction x
      (fieldCutLevelSum (fun a : ℕ × ℕ => E.source.level a.1 (a.2, false))) := by
    simpa only [E.defectLevel] using physicalRadialCut S false
  have hSource := FieldCutAction.levelSum_bool
    (fun a : ℕ × (ℕ × Bool) => E.source.level a.1 a.2)
    (fun a => E.source.projection a.1 a.2) E.source.apart hAdmitted hDefect
  exact FieldCutAction.of_shifts E.enclosure E.head E.enclosureProjection E.headNorm
    E.source (physicalLevels S true) E.sourceActions (physicalIntertwining S true)
    (full_source_sum E) E.targetSum hSource (physicalRadialCut S true)

end QG.Scalar.Integration.RegisteredEmission
