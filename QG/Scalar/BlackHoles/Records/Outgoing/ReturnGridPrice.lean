import QG.Scalar.BlackHoles.Records.Outgoing.ExactJointGates

/-! The raised field price and the loan bit combine to the same grid
baseline at every level, including the parked-to-empty return. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open QG.Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {F : Barrier}
variable {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀} {E : Base x d R}
variable {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
variable {C δ : ℝ} {G : Housing M d R s₀ C δ} {T : Ports E t}
variable {H : HousingTensor G} {P : PortBank T}

/-- The deterministic part of the joint price, before adding the
common soft, stock-spectator and rotor prices. -/
def columnGridPrice (a : JointColumn H P) : ℝ :=
  (a.level.elim 0 fun r => ScalarModel.BH.Driven.raised d R r.1.val) +
    stockPrice t (loanUp d R a.level) a.number

theorem raised_add_stock (r : LevelIndex d R s₀) (n : PortOccupations t) :
    ScalarModel.BH.Driven.raised d R r.1.val + stockPrice t (loanUp d R (some r)) n =
      massLevel d R r.1.val + stockPrice t true n := by
  by_cases h : loan d.ζ R < massLevel d R r.1.val
  · simp [ScalarModel.BH.Driven.raised, boost, loanUp, stockPrice, h, not_le_of_gt h]
  · simp [ScalarModel.BH.Driven.raised, boost, loanUp, stockPrice, h, le_of_not_gt h, add_assoc]

theorem columnGridPrice_eq (a : JointColumn H P) :
    columnGridPrice a = (a.level.elim 0 fun r => massLevel d R r.1.val) +
      stockPrice t true a.number := by
  unfold columnGridPrice
  cases a.level with
  | none => rfl
  | some r => exact raised_add_stock r a.number

theorem parked_grid_price (n : PortOccupations t) :
    ScalarModel.BH.Driven.raised d R (parked d R s₀).1.val +
      stockPrice t (loanUp d R (some (parked d R s₀))) n = stockPrice t true n := by
  rw [raised_add_stock]
  simp [parked, massLevel]

def returnedColumn (a : JointColumn H P) : JointColumn H P :=
  if a.armed then
    match a.level with
    | none => {a with level := some (parked d R s₀)}
    | some s => if s = parked d R s₀ then {a with level := none} else a
  else a

theorem returnedColumn_vector (a : JointColumn H P) :
    (returnedColumn a).vector = a.returned := by
  cases ha : a.armed with
  | false => simp [returnedColumn, JointColumn.returned, ha]
  | true =>
    cases hl : a.level with
    | none => simp [returnedColumn, JointColumn.returned, ha, hl]
    | some s =>
      by_cases hs : s = parked d R s₀ <;>
        simp [returnedColumn, JointColumn.returned, ha, hl, hs]

/-- Complete reset columns share their grid phase, with arbitrary
port occupations and all spectators preserved at the return. -/
theorem returnedColumn_grid_price (a : JointColumn H P) :
    columnGridPrice (returnedColumn a) = columnGridPrice a := by
  rw [columnGridPrice_eq, columnGridPrice_eq]
  unfold returnedColumn
  split
  · rename_i harr
    split
    · rename_i he
      simp [he, parked, massLevel]
    · rename_i s he
      split
      · rename_i hs
        simp [he, hs, parked, massLevel]
      · rfl
  · rfl

/-- The exact return gate intertwines the common scalar grid phase
on each column, including the true empty state and every bypass. -/
theorem returnGate_grid_phase (a : JointColumn H P) (q : ℝ) :
    returnGate H P (forward 1 q (columnGridPrice a) • a.vector) =
      forward 1 q (columnGridPrice (returnedColumn a)) • a.returned := by
  rw [map_smul, returnGate_apply, returnedColumn_grid_price]

end QG.Scalar.Records
