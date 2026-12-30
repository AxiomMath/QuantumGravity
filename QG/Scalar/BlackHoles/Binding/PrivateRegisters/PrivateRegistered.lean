import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateBinding
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingExtension

/-! Use the original localized source, digits and projections after
the final operating cut. All shell measurements are taken in the
same ordinary Fock realization. -/

noncomputable section

namespace QG.Scalar.Binding.PrivateRegistered

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Witness QG.Boson QG.Approximation
open PrivateSchedule (Schedule)
open PrivateBinding (Table bind)
open GlobalTableSpectrum (floor)
open MovingFillingFamilies (ActiveCell)
open PrivateMovingBridge (orderedRead indicator_read)
open MovingBlockSymmetrization (attachOccupations movingBands_disjoint)
open PrivateMovingAttachment (admissible)
open scoped Classical ENNReal

set_option maxHeartbeats 1200000

variable {c : Constants} {j : ℕ} {τ : ℝ}
    {S : Schedule (elementaryInputs c).witness radiusCalibration τ}
    (D : Table S j)
variable {axes : WeightedAxes} {m : ℕ → ℕ}
  (F : FactorFamily (elementaryBoundary c))
  (plan : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)

local notation "x₀" => QG.Scalar.Integration.finalCut F plan o

/-- The same physical subspaces, moment identities and address maps. -/
def schedule (S : Schedule (elementaryInputs c).witness radiusCalibration τ) :
    Schedule x₀ radiusCalibration τ where
  C := S.C
  constant := S.constant
  width := S.width
  first := S.first
  large := S.large
  stage := S.stage
  mono := S.mono
  diverges := S.diverges
  pos := S.pos
  slow := S.slow
  collar := S.collar
  interior := S.interior
  family n hn :=
    let Y := S.family n hn
    { source := fun i =>
        let A := Y.source i
        ⟨A.chart,A.space,A.finite,A.rank,A.fit,A.read⟩
      code := ⟨Y.code.digit,Y.code.cut,Y.code.band,Y.code.across,Y.code.gram,Y.code.mesh⟩
      inside := Y.inside }
  bands := S.bands
  floor := S.floor
  margin := S.margin
  primary := S.primary
  full := S.full
  apart := S.apart

include D in
theorem table : Table (schedule F plan o S) j where
  start := D.start
  energy := D.energy
  vacancy := fun n hn copy U _ hv I V _ hw =>
    D.vacancy n hn copy U hv (I := I) ⟨V.five,V.six⟩ hw

local notation "T" => table D F plan o

private theorem same_read {n : ℕ} (hn : D.schedule.first ≤ n) (a : ActiveCell n) :
    orderedRead (T).schedule hn a = orderedRead D.schedule hn a := by
  apply PrivateMovingExtension.ext D.schedule a
  intro v s hs hν
  apply Lp.ext
  exact (indicator_read (T).schedule hn a v hs hν).trans (indicator_read D.schedule hn a v hs hν).symm

private theorem same_raw {n : ℕ} (hn : D.schedule.first ≤ n) (a : ActiveCell n)
    (u : MovingCellCoefficients.State a.val c D.schedule.first (PrivateSchedule.digits D.schedule n)) :
    PrivateMovingBridge.raw (T).schedule hn a u = PrivateMovingBridge.raw D.schedule hn a u := by
  apply congrArg (PrivateMovingBridge.components a.val)
  change orderedRead (T).schedule hn a (MovingCellSections.curry x₀ u) =
    orderedRead D.schedule hn a (MovingCellSections.curry (elementaryInputs c).witness u)
  exact DFunLike.congr_fun (same_read D F plan o hn a) (MovingCellSections.curry x₀ u)

private theorem on_active {x : Realized c} (S : Schedule x radiusCalibration τ)
    (a : QG.Canonical.MovingProduct.Cell) (h : S.first ≤ a.scaleIndex ∧ a.band.Nonempty)
    (u : MovingCellCoefficients.State a c S.first (PrivateSchedule.digits S a.scaleIndex)) :
    PrivateMovingRows.attachment S a u =
      attachOccupations x.F (movingBands_disjoint c a.scale)
        (admissible S h.1 (⟨a,rfl,h.2⟩ : ActiveCell a.scaleIndex) u) := by
  rw [PrivateMovingRows.attachment, dite_eq_left h]
  rfl

open MovingBlockSymmetrization (OccupationCoefficients AdmissibleOccupations movingBands)

private theorem same_wave {x : Realized c} {a : QG.Canonical.MovingProduct.Cell}
    {v w : OccupationCoefficients a.hardCount} (h : v = w)
    (hv : AdmissibleOccupations (movingBands c a.scale) v)
    (hw : AdmissibleOccupations (movingBands c a.scale) w) :
    attachOccupations x.F (movingBands_disjoint c a.scale) hv =
      attachOccupations x.F (movingBands_disjoint c a.scale) hw := by
  subst w
  rfl

theorem same_attachment (a : QG.Canonical.MovingProduct.Cell) :
    PrivateMovingRows.attachment (T).schedule a = PrivateMovingRows.attachment D.schedule a := by
  apply LinearIsometry.ext
  intro u
  by_cases h : D.schedule.first ≤ a.scaleIndex ∧ a.band.Nonempty
  · let a' : ActiveCell a.scaleIndex := ⟨a,rfl,h.2⟩
    refine (on_active (T).schedule a h u).trans (Eq.trans ?_ (on_active D.schedule a h u).symm)
    exact same_wave (x := x₀) (a := a) (same_raw D F plan o h.1 a' u)
      (admissible (T).schedule h.1 a' u) (admissible D.schedule h.1 a' u)
  · have hz : u = 0 := MovingInactiveRow.state_eq_zero (elementaryInputs c).witness h u
    rw [hz]
    exact (map_zero (PrivateMovingRows.attachment (T).schedule a)).trans
      (map_zero (PrivateMovingRows.attachment D.schedule a)).symm

theorem same_moving : (T).fixed.moving = D.fixed.moving := by
  exact congrArg (MovingReserveSum.projection (H := completedHilbert))
    (funext (same_attachment D F plan o))

theorem same_fixed : (T).fixed.fixed = D.fixed.fixed := by
  exact congrArg (FixedRowProjections.aggregateFixed radiusCalibration x₀ (floor j))
    (same_moving D F plan o)

end QG.Scalar.Binding.PrivateRegistered
