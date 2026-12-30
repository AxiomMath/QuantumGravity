import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionSeparatedRow

/-! Both signed free limits of the separated, reordered compact row. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering Canonical.LogMass
open private collisionOrderedModes collisionModesCast collisionOrderedLength collisionOrderedPermutation
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionSeparatedRow
open private trialBlockPerm from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularExtension
open private hardModePermutation hardModePermutation_free from QG.Scalar.Fields.Transfers.MovingHardSpectatorBose

private theorem collisionModesCast_free (c : Constants) {m n : ℕ} (h : m = n) (t : ℝ)
    (v : Lp ℂ 2 (dm m)) :
    collisionModesCast h (hardSpectatorOriginalFree c m t v) =
      hardSpectatorOriginalFree c n t (collisionModesCast h v) := by
  subst n
  rfl

private theorem collisionOrderedModes_free (c : Constants) {n : ℕ} (I : Finset (Fin n))
    (l : ℕ) (t : ℝ) (v : Lp ℂ 2 (dm (n-I.card+(l+I.card)))) :
    collisionOrderedModes I l (hardSpectatorOriginalFree c _ t v) =
      hardSpectatorOriginalFree c _ t (collisionOrderedModes I l v) := by
  let J := collisionModesCast (collisionOrderedLength I l)
  let e := trialBlockPerm (collisionOrderedPermutation I) (Equiv.refl (Fin l))
  change hardModePermutation e (J (hardSpectatorOriginalFree c _ t v)) =
    hardSpectatorOriginalFree c _ t (hardModePermutation e (J v))
  rw [collisionModesCast_free c, hardModePermutation_free]

namespace MixedCollisionRow

variable {j : ℕ} (A : MixedCollisionRow j)

set_option maxHeartbeats 700000 in
theorem separatedOrdered_freeDecay (c : Constants) (r : ℝ) (ϑ : Cutoff)
    (v : Lp ℂ 2 (dm (A.n+2-A.inputHard.card+(A.l+A.inputHard.card)))) :
    Tendsto (fun t => A.separatedOrdered c r (hardSpectatorOriginalFree c _ t v))
      (cocompact ℝ) (𝓝 0) := by
  let J := collisionOrderedModes A.inputHard A.l
  let K := collisionOrderedModes A.outputHard A.l
  let P := hardMixedSeparatedProduct (l := A.l) A.inputHard r
  let Q := hardMixedSeparatedProduct (l := A.l) A.outputHard r
  let T := hardSpectatorCartesianRow c A.energy_measurable A.radius_nonneg
    A.kernel_measurable A.kernel_bound A.kernel_support
  let α : ℂ := Real.sqrt (((A.inputHard.card+A.l).choose A.inputHard.card : ℝ) *
    ((A.outputHard.card+A.l).choose A.outputHard.card : ℝ))
  have hv : Tendsto (fun t => T (P (hardSpectatorOriginalFree c _ t (J v))))
      (cocompact ℝ) (𝓝 0) :=
    hardMixedCartesianRow_separated_decay c A.energy_measurable A.radius_nonneg A.kernel_measurable
      A.kernel_bound A.kernel_support r ϑ A.inputHard (J v)
  have hQ := (Q.continuous.tendsto 0).comp hv
  rw [map_zero] at hQ
  have hα := hQ.const_smul α
  rw [smul_zero] at hα
  have hK := (K.symm.continuous.tendsto 0).comp hα
  rw [map_zero] at hK
  refine hK.congr fun t => ?_
  change K.symm (α • Q (T (P (hardSpectatorOriginalFree c _ t (J v))))) =
    K.symm (α • Q (T (P (J (hardSpectatorOriginalFree c _ t v)))))
  rw [show J (hardSpectatorOriginalFree c _ t v) = _ from collisionOrderedModes_free c A.inputHard A.l t v]

end MixedCollisionRow
end QG.Scalar.Fields
