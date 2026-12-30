import QG.Scalar.Laboratory.Communication.Offers.ScaledLadders
import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingSpectator
import QG.Scalar.Laboratory.Controls.LabOccupationGate

/-! Scaling every column leaves its working spectator on the same remainder space. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition

set_option autoImplicit false

/-- Scaling a vector before applying the spectator in the scaled columns
equals applying the spectator in the original columns and then scaling. -/
theorem workingSpectator_scaledColumns_apply {H : Hilbert} {ι : Type}
    (S : Sectors H) (scale : ℝ) (D : Columns H ι) (R : Op D.rem) (v : H.E) :
    workingSpectator (ScaledLadders.columns S scale D) R (S.scaling scale v) =
      S.scaling scale (workingSpectator D R v) := by
  let J := unitaryOp (S.scaling scale)
  have hEq : workingSpectator (ScaledLadders.columns S scale D) R * J =
      J * workingSpectator D R := by
    apply onTotal (QG.Scalar.Laboratory.labColumnTotal D)
    rintro ⟨a, u⟩
    change workingSpectator (ScaledLadders.columns S scale D) R
      ((ScaledLadders.columns S scale D).V a u) = S.scaling scale (workingSpectator D R (D.V a u))
    calc
      _ = (ScaledLadders.columns S scale D).V a (R u) :=
        workingSpectator_apply (ScaledLadders.columns S scale D) R a u
      _ = _ := congrArg (S.scaling scale) (workingSpectator_apply D R a u).symm
  exact DFunLike.congr_fun hEq v

end QG.Scalar.Measurements.Laboratory
