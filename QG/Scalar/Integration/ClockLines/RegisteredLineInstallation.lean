import QG.Scalar.Integration.Charts.RegisteredChartClock
import QG.Scalar.Integration.ClockLines.RegisteredMarkedLine
import QG.Scalar.Integration.ClockLines.RegisteredMarkedOld

/-! The coefficient read on the original binding and placement
gives the old analysis and exact past trim on the smaller chart. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredReserveInputs

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation QG.Scalar.Binding
open QG.Scalar.Binding.OccupiedReserve (marked)
open Canonical.MovingProduct (Cell Old)
open QG.Scalar.Binding.MovingOldAnalysis (lineProjection)
open ChartRestriction (markedTable)
open RegisteredClockBlocks (ofClock)

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {τ : ℝ}
    {S : PrivateSchedule.Schedule (elementaryInputs c).witness radiusCalibration τ}
    {T : PrivateBinding.Table S n} (O : RegisteredReserveInputs (.marked T))
    {axes : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    {s : ℝ} (hs : 0 < s) (hr : s ≤ (finalCut F p o).Q.cutoff.chart.radius)

local notation "X" => @finalCut c axes m F p o
local notation "f" => @registeredFactors c axes m F p o
local notation "Y" => ChartRestriction.cut X hs hr
local notation "g" => ChartRestriction.maps X hs hr f
local notation "S₀" => PrivateRegistered.schedule F p o S
local notation "T₀" => PrivateRegistered.table T F p o
local notation "T₁" => markedTable X hs hr S₀ T₀

set_option backward.isDefEq.respectTransparency false in
/-- Restriction preserves the literal analysis on every cell, including
the unused coefficients. The old image is computed from the installed
occupied unitary, with the supplied completion of the marked table. -/
theorem restrictedOld (hO : F.occupied.map = O.occupied.map)
    (hB : F.binding.map = (PrivateBinding.bind T).map)
    (K : FixedCompression.Completion (T₁).fixed g) (hC : 0 < S.C)
    {J : ℝ} (d : Canonical.BH.HighClock X f J)
    (Z : ∀ a : Cell, Between (d.H a.dyad) (OccupiedSynthesis.E c n a))
    (hLine : ∀ a v, Z a (lineProjection d a v) = Z a v)
    (read : O.analyse = (ofClock F p o d).markedRead F.placement T Z) :
    let d' := ChartRestriction.clock X hs hr d
    let M := FixedCompression.assignment (T₁).fixed K
    let P := OccupiedReserve.product (marked T₁) K hC S.width
    let I := O.markedCarrierInstallation F p o hs hr hO K
    ∃ old : Old (MovingInstallation.oldImage I) P d',
      (∀ a u, old.analyse a u = (marked T₁).fromState K hC S.width a (Z a u)) ∧
      (∀ a, (P.row a).attach = PrivateMovingRows.attachment T.schedule a) ∧
      ∀ j v, O.Q j v = v → Canonical.LateRanges.pastTrim d' j v →
        M.moving ((g).occupied.symm v) = 0 := by
  intro d' M P I
  have hRead (a : Cell) (v : completedHilbert.E) :
      Z a (MovingOldAnalysis.blockRead d' a.dyad (O.Q a.dyad v)) =
        O.analyse a (O.Q a.dyad v) := by
    have h := RegisteredClockBlocks.ofClock_markedRead_apply F p o d T Z hB a (O.Q a.dyad v)
    change Z a (MovingOldAnalysis.blockRead d a.dyad (O.Q a.dyad v)) = _
    rw [read]
    exact h.symm
  obtain ⟨old, value⟩ := O.markedCarrierOld F p o hs hr hO K hC d' Z hLine hRead
  refine ⟨old, value, fun a => ?_, OccupiedLine.oldTrim old⟩
  exact (ChartRestriction.markedRows X hs hr S₀ T₀ a).trans
    (PrivateRegistered.same_attachment T F p o a)

end QG.Scalar.Integration.RegisteredReserveInputs
