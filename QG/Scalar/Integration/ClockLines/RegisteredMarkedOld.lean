import QG.Scalar.Integration.Charts.RegisteredMarkedCarrier
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedLine

/-! The original clock-line coefficients give the old analysis in the
literal marked product on the restricted carrier. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredReserveInputs

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation QG.Scalar.Binding
open Canonical.MovingProduct (Cell Old)
open MovingOldAnalysis (blockRead lineProjection)
open OccupiedReserve (marked)

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {τ : ℝ}
    {S : PrivateSchedule.Schedule (elementaryInputs c).witness radiusCalibration τ}
    {T : PrivateBinding.Table S n} (O : RegisteredReserveInputs (.marked T))
    {axes : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    {s : ℝ} (hs : 0 < s) (hr : s ≤ (finalCut F p o).Q.cutoff.chart.radius)

local notation "x₀" => @finalCut c axes m F p o
local notation "x₁" => ChartRestriction.cut x₀ hs hr
local notation "f₁" => ChartRestriction.maps x₀ hs hr (registeredFactors F p o)
local notation "T₁" =>
  ChartRestriction.markedTable x₀ hs hr (PrivateRegistered.schedule F p o S)
    (PrivateRegistered.table T F p o)

set_option backward.isDefEq.respectTransparency false in
/-- The marked old analysis uses the supplied line coefficients and the
same fixed completion as the restricted occupied installation. -/
theorem markedCarrierOld (hO : F.occupied.map = O.occupied.map)
    (K : FixedCompression.Completion (T₁).fixed f₁) (hC : 0 < S.C)
    {J : ℝ} (d : Canonical.BH.HighClock x₁ f₁ J)
    (Z : ∀ a : Cell, Between (d.H a.dyad) (OccupiedSynthesis.E c n a))
    (hLine : ∀ a v, Z a (lineProjection d a v) = Z a v)
    (hRead : ∀ a (v : completedHilbert.E),
      Z a (blockRead d a.dyad (O.Q a.dyad v)) = O.analyse a (O.Q a.dyad v)) :
    ∃ old : Old (MovingInstallation.oldImage (O.markedCarrierInstallation F p o hs hr hO K))
      (OccupiedReserve.product (marked T₁) K hC S.width) d,
      ∀ a u, old.analyse a u = (marked T₁).fromState K hC S.width a (Z a u) := by
  let D := marked T₁
  have hSum (j : ℕ) (v : completedHilbert.E) : HasSum (fun a : Cell => if a.dyad = j then
      D.attachment a (Z a (blockRead d a.dyad (O.Q j v))) else 0)
      ((FixedCompression.assignment D.fixed K).moving ((f₁).occupied.symm (O.Q j v))) := by
    refine (O.markedCarrierMovingSum F p o hs hr hO j v).congr_fun ?_
    intro a
    by_cases ha : a.dyad = j
    · simp only [ite_eq_left ha]
      subst j
      exact congrArg (D.attachment a) (hRead a v)
    · simp only [ite_eq_right ha]
  refine ⟨OccupiedLine.assignedOld D K hC S.width
    (MovingInstallation.oldImage (O.markedCarrierInstallation F p o hs hr hO K))
    d Z hLine hSum, ?_⟩
  intro a u
  rfl

end QG.Scalar.Integration.RegisteredReserveInputs
