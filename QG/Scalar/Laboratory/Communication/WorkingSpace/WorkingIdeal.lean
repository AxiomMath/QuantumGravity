import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingGate
import QG.Scalar.Laboratory.Communication.Offers.PilotOffer

/-! The columnwise remainder operator passes through every ideal pilot flag. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι β : Type} {A : OscFrame w ι}

/-- Apply the remainder operator before the ideal pilot row or to its output
at any flag, including the rejection flag. -/
theorem workingSpectator_idealPilotRow (D : Ordinary A) (R : Op D.rem)
    (enabled : Bool) (write : Iso x.H x.H) (p : (ι → ℕ) → ι → ℕ)
    (hWrite : ∀ d v, write (D.V d v) = D.V (p d) v) (l : β) (f : Option β) (v : x.H.E) :
    workingSpectator D.toColumns R (idealPilotRow enabled write l v f) =
      idealPilotRow enabled write l (workingSpectator D.toColumns R v) f := by
  have hApply : workingSpectator D.toColumns R (write v) =
      write (workingSpectator D.toColumns R v) :=
    DFunLike.congr_fun (workingSpectator_commute_writer D R write.toContinuousLinearMap p hWrite).eq v
  cases f with
  | none => cases enabled <;> simp [idealPilotRow, hApply]
  | some k => by_cases hk : k = l <;> cases enabled <;> simp [idealPilotRow, hk]

end QG.Scalar.Measurements.Laboratory
