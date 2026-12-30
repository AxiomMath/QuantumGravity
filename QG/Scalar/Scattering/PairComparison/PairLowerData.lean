import QG.Scalar.Scattering.PairComparison.PairShiftInstallation
import QG.Scalar.Scattering.PairComparison.PairClockInstallation
import QG.Scalar.Scattering.PairComparison.PairClockSplice
import QG.Scalar.Scattering.LowerClock.LowerClockDataEnds
import QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression

/-! Lower comparison for the second fit. The active-scalar restriction
applies only to the two incoming slots of the raising kernel. The
count splice uses the original pair and mark bands at every mass. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass RadialGroup RadialDelay UpperClock
open Canonical.LowerClock (low)

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {ϑ : Cutoff} {B : ℝ}

structure PairLowerData (p : Packets x) (A : CollisionData) (ϑ : Cutoff) (B : ℝ) where
  positive : 0 < B
  half : B ≤ c.mass/2
  shift : Flow x
  insert : Flow x
  scalar : shift.entries (pairShiftEntry x (hardShiftData c positive half))
  original : insert.entries (pairClockSplice p A ϑ canonicalActiveBands B (lowerClockCarrier x ϑ).op)
  shiftBounds : ∀ s, (∀ v, low x B (shift.run s v - v) = shift.run s v - v) ∧
    GraphControl x.F.energy (shift.run s) ∧ DS.jointPowers x.F (shift.run s) ∧
    ∀ out, FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp (shift.run s)) ∧
      translates x (shift.run s) out 1
  insertBounds : ∀ s, (∀ v, low x B (insert.run s v - v) = insert.run s v - v) ∧
    GraphControl x.F.energy (insert.run s) ∧ DS.jointPowers x.F (insert.run s) ∧
    ∀ out, FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp (insert.run s)) ∧
      translates x (insert.run s) out
        (1 - low x B + collision x ((if out then -1/2 else 1/2) * s) * low x B)

theorem PairLowerData.outside (Y : PairLowerData p A ϑ B) (v : x.H.E) :
    let u := x.F.energy.P (Ioo 0 B)ᶜ v
    Y.shift.run 1 u = u ∧ Y.insert.run 1 u = u :=
  ⟨lowerClock_fixes_outside _ (Y.shiftBounds 1).1 v,
    lowerClock_fixes_outside _ (Y.insertBounds 1).1 v⟩

theorem PairLowerData.cell {M : RadialDelay.UpperMesh}
    (Y : PairLowerData p A ϑ (c.mass * M.B)) (j : ℕ) (v : x.H.E) :
    let u := cellProjection x M j v
    Y.shift.run 1 u = u ∧ Y.insert.run 1 u = u := by
  let E := (Ioo 0 (c.mass * M.B))ᶜ
  have hsub : UpperClock.cellEvent c M j ⊆ E := by
    intro e he hlow
    have h : M.B ≤ M.edge j := M.first ▸ M.ordered.monotone (Nat.zero_le j)
    have hB := (le_div_iff₀ (planck_pos c)).mp (h.trans he.1)
    exact hlow.2.not_ge (by simpa only [mul_comm] using hB)
  have he : x.F.energy.P E * cellProjection x M j = cellProjection x M j := by
    change x.F.energy.P E * x.F.energy.P (UpperClock.cellEvent c M j) = _
    rw [← x.F.energy.inter _ _ measurableSet_Ioo.compl (cellEvent_measurable c M j),
      inter_eq_self_of_subset_right hsub]
    rfl
  have h := Y.outside (cellProjection x M j v)
  dsimp only at h
  rwa [show x.F.energy.P (Ioo 0 (c.mass * M.B))ᶜ (cellProjection x M j v) =
    cellProjection x M j v from DFunLike.congr_fun he v] at h

end QG.Scalar.Scattering
