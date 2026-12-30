import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificateStage0
import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificateStage1
import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificateStage2

namespace QG.Scalar.Scattering
open ScalarModel RecoilClearing RecoilCertificate

private def actualStage (n : ℕ) : Field :=
  jetClearedPartialTree den 1 2 half (-1) mom weight (RecoilInputs.rho centre) n

private theorem actualStage_succ (n : ℕ) :
    actualStage (n + 1) =
      correct n (actualStage n) (jetEulerAt 1 2 half (-1) mom (actualStage n)) := rfl

private theorem actualStage_zero : actualStage 0 = field0 := field0_eq.symm

private theorem actualStage_one : actualStage 1 = field1 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, actualStage_succ, actualStage_zero, ← advance0]

private theorem actualStage_two : actualStage 2 = field2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, actualStage_succ, actualStage_one, ← advance1]

/-- The cleared finite action agrees with the closed form at the recoil centre used
by the five-packet construction. -/
theorem recoilClearedValue_at_centre :
    recoilClearedValue (99 / 100 : ℚ) (1 / 2) (1 / 4) =
      recoilClearedTarget (99 / 100 : ℚ) (1 / 4) := by
  rw [recoilClearedValue, jetClearedTreeOn_eq _ recoilSlots_toFinset]
  change jetLagrangianAt 1 2 half (-1) mom (actualStage 2) Finset.univ = _
  rw [actualStage_two]
  exact finish

end QG.Scalar.Scattering
