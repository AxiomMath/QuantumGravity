import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialMarkedCore
import QG.Scalar.Scattering.Collision.Generators.AdjustedCollisionBlocks

/-! The full trial law on the arities that enter the fixed-total Wick sum. -/

noncomputable section
open MeasureTheory Set
namespace QG.Scalar.Scattering
open ScalarModel

open private trialQuarticBlock_zero from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPairCore

theorem trialPrescribedBlock_eq_trialQuarticMarked_add_higherOrdinary
    (A : CollisionData) (c : Constants) (β : ℝ → ℝ) (r s : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) :
    trialPrescribedBlock A c β r s =
      (trialQuarticMarkedBlock A c β + higherOrdinaryBlock A c univ) r s := by
  by_cases h : (r,s) = (2,2)
  · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h
    simp only [Pi.add_apply, trialQuarticMarkedBlock, trialQuarticBlock]
    simp [originalMarkBlock, addedMarkBlock, higherOrdinaryBlock]
  have he : trialPrescribedBlock A c β r s = prescribedBlock A c true r s := by
    unfold trialPrescribedBlock
    split
    · exact (h rfl).elim
    · rfl
  rw [he, prescribedBlock_true_eq_pair_and_marks_add_ordinary A c r s hr hs]
  have hz : trialQuarticBlock A c β r s = 0 := by
    have hr' : r = 2+(r-2) := by omega
    have hs' : s = 2+(s-2) := by omega
    have hd : ¬(r-2 = 0 ∧ s-2 = 0) := fun ⟨ha,hb⟩ => h (Prod.ext (by omega) (by omega))
    have hh := trialQuarticBlock_zero A c β (r-2) (s-2) hd
    rw [← hr', ← hs'] at hh
    exact hh
  simp only [Pi.add_apply, adjustedPairAndMarksBlock, trialQuarticMarkedBlock, hz, zero_add]
  have hq : pairOnlyBlock (pairKernel A c true) r s = 0 := by simp [pairOnlyBlock, h]
  rw [hq, zero_add]

private theorem fixedTotalLiftElement_congr_active (M L : BlockLaw)
    (he : ∀ a b, M (2+a) (2+b) = L (2+a) (2+b))
    (P : Four) (N : ℕ) (u v : ∀ n, Sector (2+n)) :
    fixedTotalLiftElement M P N u v = fixedTotalLiftElement L P N u v := by
  simp only [fixedTotalLiftElement, fixedTotalLifted, fixedTotalEntry, he]

end QG.Scalar.Scattering
