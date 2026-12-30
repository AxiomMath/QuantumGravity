import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingSpectator
import QG.Scalar.Laboratory.Communication.Offers.PilotCommutation

/-! A columnwise remainder operator commutes with working gates and writers. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Recognition Canonical.Timing
open ScalarModel.Lab (Means Ordinary Step)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} {A : OscFrame w ι}

/-- An ordinary writer that applies an occupation function with the remainder
held fixed commutes with the same remainder operator on every column. -/
theorem workingSpectator_commute_writer (D : Ordinary A) (R : Op D.rem)
    (write : Op x.H) (p : (ι → ℕ) → ι → ℕ)
    (hWrite : ∀ d v, write (D.V d v) = D.V (p d) v) :
    Commute (workingSpectator D.toColumns R) write := by
  apply onTotal (QG.Scalar.Laboratory.labColumnTotal D.toColumns)
  rintro ⟨d, v⟩
  change workingSpectator D.toColumns R (write (D.V d v)) =
    write (workingSpectator D.toColumns R (D.V d v))
  simp only [hWrite, workingSpectator_apply]

/-- The differentiated path with the prescribed separated steps and identity
initial value commutes with the columnwise remainder operator at every date. -/
theorem workingSpectator_commute_gateDerivative [Fintype ι]
    {D : Ordinary A} {S ε : ℝ} {y : Means ι} {g : List (Step ι)} {slots : List (ℝ × ℝ)}
    (C : Circle D S ε y g slots) (R : Op D.rem) (hUse : uses C (StageParity.drive D S))
    (hSep : ∀ k : Fin g.length, QG.Scalar.Laboratory.labStepSeparated (g.get k))
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G)
    (hInit : ∀ v, G (-1) v = v) (u : ℝ) :
    Commute (workingSpectator D.toColumns R) (unitaryOp (G u)) :=
  gateDerivative_commute_of_does C hUse hSep
    (fun _ _ hU => QG.Scalar.Laboratory.labOrdinary_does_commute D _ R (workingSpectator_apply D.toColumns R) hU)
    hG hInit u

end QG.Scalar.Measurements.Laboratory
