import QG.Canonical.BlackHoles.EmissionShift
import QG.Scalar.Scattering.Transport.FieldCutLevels
import QG.Scalar.Scattering.Transport.FieldEmissionProfile
import QG.Scalar.Scattering.Transport.FieldVacancySum

/-! Scalar cut actions for the full defect and target sums of the emission shifts. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical QG.Canonical.BindingRanges

namespace QG.Scalar.Scattering

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x} {D₀ second A : ℕ → Op x.H}
  {L : LaterVacancies f D₀ second}

private theorem fieldEmission_levels (D : EmissionShift.Data L A) (output : Bool)
    (P : ℕ × ℕ → Op x.H) (hP : ∀ a, Body.project (P a))
    (hApart : Pairwise fun a b => P a * P b = 0)
    (hCopy : ∀ a u, (D.patch output a.2 a.1).reads (P a u))
    (hRadial : ∀ a u, (D.profiles output a.2 a.1).reads x (P a u)) :
    FieldCutAction x (fieldCutLevelSum P) := by
  intro v hv
  let V (a : ℕ × ℕ) := D.patch output a.2 a.1
  have hVacancies : Pairwise fun a b => (V a).apart (V b) := by
    rintro ⟨k, j⟩ ⟨l, i⟩ hne
    by_cases hj : j = i
    · subst i
      exact D.patchApart output j (fun h => hne (Prod.ext h rfl))
    · have h := L.apart (show (output,j) ≠ (output,i) from fun he => hj (congrArg Prod.snd he))
      have hk := D.patchWithin output j k
      have hl := D.patchWithin output i l
      exact ⟨h.1.mono hk.1 hl.1, h.2.mono hk.2 hl.2⟩
  refine FieldCutSequence.of_vacancies V hVacancies
    (fun j => fieldCutLevelSum_hasSum P hP hApart (v j))
    (fieldCut_bound_op (fieldCutLevelSum P) hv) (fun a j => hCopy a (v j)) ?_
  intro a
  exact FieldCutSequence.of_emissionProfile (V a) (D.profiles output a.2 a.1)
    (fieldCut_bound_op (P a) hv) (fun j => hCopy a (v j)) (fun j => hRadial a (v j))

/-- The sum of the defect levels satisfies every scalar cut test on bounded inputs. -/
theorem FieldCutAction.emissionDefect (D : EmissionShift.Data L A) :
    FieldCutAction x (fieldCutLevelSum (fun a : ℕ × ℕ => D.source.level a.1 (a.2,false))) := by
  refine fieldEmission_levels D false _ (fun a => D.source.projection a.1 (a.2,false)) ?_
    (fun a => D.defectCopy a.2 a.1) (fun a => D.defectRadial a.2 a.1)
  intro a b hab
  have hne : (a.1,(a.2,false)) ≠ (b.1,(b.2,false)) := fun h =>
    hab (congrArg (fun p : ℕ × (ℕ × Bool) => (p.1,p.2.1)) h)
  exact D.source.apart hne

/-- The sum of the target levels satisfies every scalar cut test on bounded inputs. -/
theorem FieldCutAction.emissionTarget (D : EmissionShift.Data L A) :
    FieldCutAction x (fieldCutLevelSum (fun a : ℕ × ℕ => D.target.level a.1 a.2)) :=
  fieldEmission_levels D true _ (fun a => D.target.projection a.1 a.2) D.target.apart
    (fun a => D.targetCopy a.2 a.1) (fun a => D.targetRadial a.2 a.1)

end QG.Scalar.Scattering
