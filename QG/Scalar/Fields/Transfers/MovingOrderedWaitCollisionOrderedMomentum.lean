import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionSeparatedRow

/-! The reordered compact coefficient conserves the original full
spatial charge before the two unchanged soft lists are restored. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering
open private collisionOrderedModes collisionModesCast collisionOrderedLength collisionOrderedPermutation
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionSeparatedRow
open private trialBlockPerm from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularExtension
open private hardModePermutation hardModePermutation_ae from QG.Scalar.Fields.Transfers.MovingHardSpectatorBose
open private permModes permModes_apply permModes_preserving from QG.Boson.Removal
open private hardMomentumEvent hardMomentumEvent_measurable from QG.Scalar.Fields.Transfers.MovingHardSpectatorConservation

private theorem collisionModesCast_momentum {B : Set Space3} (hB : MeasurableSet B) (h : ℝ)
    {m n : ℕ} (e : m = n) (v : Lp ℂ 2 (dm m)) :
    collisionModesCast e (hardMomentumCut hB h m v) = hardMomentumCut hB h n (collisionModesCast e v) := by
  subst n
  rfl

private theorem collisionModePermutation_momentum {B : Set Space3} (hB : MeasurableSet B) (h : ℝ)
    {n : ℕ} (e : Equiv.Perm (Fin n)) (v : Lp ℂ 2 (dm n)) :
    hardModePermutation e (hardMomentumCut hB h n v) = hardMomentumCut hB h n (hardModePermutation e v) := by
  let Q := hardMomentumEvent_measurable hB h n
  apply Lp.ext
  filter_upwards [hardModePermutation_ae e (hardMomentumCut hB h n v),
    hardModeCut_ae Q (hardModePermutation e v), hardModePermutation_ae e v,
    (permModes_preserving e).quasiMeasurePreserving.ae (hardModeCut_ae Q v)] with z h₁ h₂ h₃ h₄
  change hardModePermutation e (hardMomentumCut hB h n v) z =
    hardModeCut Q (hardModePermutation e v) z
  rw [h₁, h₂, Function.comp_apply]
  change hardModeCut Q v (permModes e z) = _
  rw [h₄]
  have he : permModes e z ∈ hardMomentumEvent h n B ↔ z ∈ hardMomentumEvent h n B := by
    simp only [hardMomentumEvent, mem_ofPred_eq, permModes_apply, freeTotal_space, Function.comp_apply]
    rw [Equiv.sum_comp e (fun i => h • z.1 i)]
  by_cases hz : z ∈ hardMomentumEvent h n B
  · rw [indicator_of_mem (he.mpr hz), indicator_of_mem hz, h₃]
    rfl
  · rw [indicator_of_notMem (mt he.mp hz), indicator_of_notMem hz]

private theorem collisionOrderedModes_momentum {B : Set Space3} (hB : MeasurableSet B) (h : ℝ)
    {n : ℕ} (I : Finset (Fin n)) (l : ℕ) (v : Lp ℂ 2 (dm (n-I.card+(l+I.card)))) :
    collisionOrderedModes I l (hardMomentumCut hB h _ v) =
      hardMomentumCut hB h _ (collisionOrderedModes I l v) := by
  let J := collisionModesCast (collisionOrderedLength I l)
  let e := trialBlockPerm (collisionOrderedPermutation I) (Equiv.refl (Fin l))
  change hardModePermutation e (J (hardMomentumCut hB h _ v)) =
    hardMomentumCut hB h _ (hardModePermutation e (J v))
  rw [show J (hardMomentumCut hB h _ v) = _ from
    collisionModesCast_momentum hB h (collisionOrderedLength I l) v,
    collisionModePermutation_momentum]

namespace MixedCollisionRow

variable {j : ℕ} (A : MixedCollisionRow j)

set_option maxHeartbeats 850000 in
theorem separatedOrdered_momentum {B : Set Space3} (hB : MeasurableSet B) (c : Constants) (r : ℝ)
    (v : Lp ℂ 2 (dm (A.n+2-A.inputHard.card+(A.l+A.inputHard.card)))) :
    A.separatedOrdered c r (hardMomentumCut hB c.hbar _ v) =
      hardMomentumCut hB c.hbar _ (A.separatedOrdered c r v) := by
  let J := collisionOrderedModes A.inputHard A.l
  let K := collisionOrderedModes A.outputHard A.l
  let P := hardMixedSeparatedProduct (l := A.l) A.inputHard r
  let Q := hardMixedSeparatedProduct (l := A.l) A.outputHard r
  let T := hardSpectatorCartesianRow c A.energy_measurable A.radius_nonneg
    A.kernel_measurable A.kernel_bound A.kernel_support
  let α : ℂ := Real.sqrt (((A.inputHard.card+A.l).choose A.inputHard.card : ℝ) *
    ((A.outputHard.card+A.l).choose A.outputHard.card : ℝ))
  apply K.injective
  change K (K.symm (α • Q (T (P (J (hardMomentumCut hB c.hbar _ v)))))) =
    K (hardMomentumCut hB c.hbar _ (K.symm (α • Q (T (P (J v))))))
  rw [K.apply_symm_apply, show K (hardMomentumCut hB c.hbar _ (K.symm (α • Q (T (P (J v)))))) = _ from
    collisionOrderedModes_momentum hB c.hbar A.outputHard A.l _]
  change α • Q (T (P (J (hardMomentumCut hB c.hbar _ v)))) =
    hardMomentumCut hB c.hbar _ (K (K.symm (α • Q (T (P (J v))))))
  rw [K.apply_symm_apply, map_smul, show J (hardMomentumCut hB c.hbar _ v) = _ from
    collisionOrderedModes_momentum hB c.hbar A.inputHard A.l v]
  dsimp only [P, Q, T]
  rw [← hardMomentumCut_mixedSeparatedProduct hB A.inputHard A.inputNonempty,
    hardMomentumCut_cartesianRow, hardMomentumCut_mixedSeparatedProduct hB A.outputHard A.outputNonempty]

end MixedCollisionRow
end QG.Scalar.Fields
