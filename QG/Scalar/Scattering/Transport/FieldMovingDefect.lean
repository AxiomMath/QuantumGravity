import QG.Scalar.Scattering.Transport.FieldBindingCopies
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedBank

/-! Scalar cut actions for the moving defect reserve and the complete old image. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BindingRanges

namespace QG.Scalar.Scattering

open QG.Scalar.Binding
open MovingVacancyGeometry (defectReference lateStrip oldStrip recoilRadius_pos)
open private OccupiedBank.reference_recoil from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedBank
open private MovingPhysicalLevels.onBall from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalLevels

set_option autoImplicit false

variable {b : Radius} {c : Constants} {x : Realized c}
  (p : Body.Calibration b) {Q : ℕ → Op x.H} (H : MovingPhysicalLevels.Heads x Q)

/-- Insertion of the full late head into one defect bank gives the scalar
cut tests on every bounded sequence of ambient inputs. -/
theorem FieldCutAction.reserve (j : ℕ) : FieldCutAction x (OccupiedBank.reserve p H j) := by
  intro v hv
  let u (i : ℕ) : (MovingPhysicalLevels.source H j).E := ⟨Q j (v i), ⟨v i, rfl⟩⟩
  have hu : ∃ C : ℝ, ∀ i, ‖u i‖ ≤ C := fieldCut_bound_op (Q j) hv
  exact FieldCutSequence.of_physicalEmbedding
    (MovingDefectCopies.plans (defectReference p) j (recoilRadius_pos j)
      (OccupiedBank.reference_recoil p j))
    (MovingPhysicalLevels.onBall H j) u hu

/-- The old image has the scalar cut action if its moving projection does
and the complementary part is the sum of the physical defect reserves. -/
theorem FieldCutAction.oldImage (M I : Op x.H) (R : ℕ → Op x.H)
    (hM : FieldCutAction x M)
    (hsum : ∀ v : x.H.E, HasSum (fun j => OccupiedBank.reserve p H j (R j v)) ((1 - M) (I v))) :
    FieldCutAction x I := by
  have hDefect : FieldCutAction x ((1 - M) * I) := by
    intro v hv
    let V (j : ℕ) := MovingVacancyBanks.bank x (oldStrip p) lateStrip (defectReference p) (.defect j)
    have hApart : Pairwise (fun j k => (V j).apart (V k)) := by
      intro j k hjk
      exact MovingVacancyBanks.apart x (oldStrip p) lateStrip (defectReference p)
        (fun h => hjk (MovingPatch.defect.inj h))
    exact FieldCutSequence.of_vacancies V hApart (fun i => hsum (v i))
      (fieldCut_bound_op ((1 - M) * I) hv)
      (fun j i => OccupiedBank.reads p H j (R j (v i)))
      (fun j => ((FieldCutAction.reserve p H j).mul (R j)) v hv)
  have hSum := (hM.mul I).add hDefect
  have hOperator : M * I + (1 - M) * I = I := by
    rw [sub_mul, one_mul]
    abel
  rwa [hOperator] at hSum

end QG.Scalar.Scattering
