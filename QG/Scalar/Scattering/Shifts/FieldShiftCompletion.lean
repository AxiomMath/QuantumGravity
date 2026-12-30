import QG.Scalar.Scattering.Transport.FieldCutChains
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingCompletion

/-! Cut actions of the shift levels and their unitary completion before registration. -/

noncomputable section

open ContinuousLinearMap

namespace QG.Scalar.Scattering

open ScalarModel

set_option autoImplicit false

/-- The actual head projection and the successor sum supply the action of all shift levels. -/
theorem FieldCutAction.shiftLevels {c : Constants} {x : Realized c} {ι : Type}
    (A : QG.Scalar.Binding.ShiftLevels x.H ι) (T : Op x.H)
    (hsum : ∀ v, HasSum (fun i => A.level 0 i v) (T v))
    (hHead : FieldCutAction x T)
    (hTail : FieldCutAction x (fieldCutLevelSum (fun a : ℕ × ι => A.level (a.1 + 1) a.2))) :
    FieldCutAction x (fieldCutLevelSum (fun a : ℕ × ι => A.level a.1 a.2)) := by
  have hEq : fieldCutLevelSum (A.level 0) = T := by
    apply ContinuousLinearMap.ext
    intro v
    have h := fieldCutLevelSum_hasSum (H := x.H) (A.level 0) (A.projection 0)
      (fun i j hij => A.apart (show (0, i) ≠ (0, j) from fun e => hij (congrArg Prod.snd e))) v
    exact h.unique (hsum v)
  refine FieldCutAction.levelSum_head_tail (fun a : ℕ × ι => A.level a.1 a.2)
    (fun a => A.projection a.1 a.2) A.apart ?_ hTail
  change FieldCutAction x (fieldCutLevelSum (A.level 0))
  rwa [hEq]

/-- The unitary assembled from the two physical shifts has a cut action on its displacement. -/
theorem FieldCutAction.of_shifts {c : Constants} {x : Realized c} {ι κ : Type}
    (P V : Op x.H) (hP : IsStarProjection P) (hV : ∀ v, ‖V v‖ = ‖P v‖)
    (source : QG.Scalar.Binding.ShiftLevels x.H ι) (target : QG.Scalar.Binding.ShiftLevels x.H κ)
    (hSource : source.PhysicalIntertwining) (hTarget : target.PhysicalIntertwining)
    (hsumSource : ∀ v, HasSum (fun i => source.level 0 i v) (P v))
    (hsumTarget : ∀ v, HasSum (fun i => target.level 0 i v) ((V * V.adjoint) v))
    (hCutSource : FieldCutAction x (fieldCutLevelSum (fun a : ℕ × ι => source.level a.1 a.2)))
    (hCutTarget : FieldCutAction x (fieldCutLevelSum (fun a : ℕ × κ => target.level a.1 a.2))) :
    FieldCutAction x (unitaryOp (QG.Scalar.Binding.BindingCompletion.unitary
      (QG.Scalar.Binding.BindingCompletion.ofShifts P V hP hV source target hsumSource hsumTarget)) - 1) := by
  let D := QG.Scalar.Binding.BindingCompletion.ofShifts P V hP hV source target hsumSource hsumTarget
  let U := QG.Scalar.Binding.BindingCompletion.unitary D
  change FieldCutAction x (unitaryOp U - 1)
  apply FieldCutAction.of_completion_hasSum U (source.chain hSource) (target.chain hTarget)
    hCutSource hCutTarget
  intro v
  have hFixed : U (P v) = V v := by
    change (unitaryOp U * P) v = V v
    rw [QG.Scalar.Binding.BindingCompletion.unitaryOp_eq]
    exact DFunLike.congr_fun (QG.Scalar.Binding.BindingCompletion.operator_fixed D) v
  have hDifference : U v - target.shift (source.shift.toContinuousLinearMap.adjoint v) = V v := by
    have h := (QG.Scalar.Binding.BindingCompletion.completion D).2.2 v
    change U v = U (P v) + target.shift (source.shift.toContinuousLinearMap.adjoint v) at h
    rw [h, add_sub_cancel_right, hFixed]
  have hHead : (V * V.adjoint) (U v) = V v := by
    have hTargetProjector : pullOp U.symm P = V * V.adjoint :=
      QG.Scalar.Binding.BindingCompletion.target_projector D
    rw [← hTargetProjector]
    change U (P (U.symm (U v))) = V v
    rw [LinearIsometryEquiv.symm_apply_apply, hFixed]
  change HasSum (fun i => target.level 0 i (U v))
    (U v - target.shift (source.shift.toContinuousLinearMap.adjoint v))
  rw [hDifference]
  simpa only [hHead] using hsumTarget (U v)

end QG.Scalar.Scattering
