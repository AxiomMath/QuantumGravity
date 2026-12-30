import QG.Scalar.Integration.Charts.RegisteredMarkedImage
import QG.Scalar.Integration.Experiments.RegisteredMarkedOccupied
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedInverseRead

/-! Install the original marked image on the actual restricted factor maps
and read its inverse using the same analysis and marked radix. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredReserveInputs

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation QG.Scalar.Binding
open Canonical.MovingProduct (Cell)
open OccupiedReserve (marked)
open OccupiedColumn.Reserve (column occupy shifts)
open MovingPhysicalLevels (Heads HeadVacancyOrthogonal)
open MovingVacancyGeometry (defectReference)

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {τ : ℝ}
    {S : PrivateSchedule.Schedule (elementaryInputs c).witness radiusCalibration τ}
    {T : PrivateBinding.Table S n} (O : RegisteredReserveInputs (.marked T))
    {axes : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)

local notation "x₀" => @finalCut c axes m F p o
local notation "S₀" => PrivateRegistered.schedule F p o S
local notation "T₀" => PrivateRegistered.table T F p o
local notation "d₀" => defectReference radiusCalibration

private theorem finalHeads : Heads x₀ O.Q :=
  ⟨O.heads.project, O.heads.apart, O.heads.positiveNumber, O.heads.recoil,
    O.heads.momentum, O.heads.sign, O.heads.mate, O.heads.rotation⟩

private theorem finalActions : OccupiedActions.AnalysisCovariance (x := x₀) (n := n) O.analyse :=
  ⟨O.actions.momentum, O.actions.scalar, O.actions.mate, O.actions.rotation⟩

private theorem finalCovariance (j : ℕ) : Canonical.EmissionCovariance.Data (x := x₀) (O.Q j) :=
  ⟨(O.covariance j).momentum, (O.covariance j).scalar, (O.covariance j).mate,
    (O.covariance j).rotation⟩

private theorem finalLateApart : HeadVacancyOrthogonal (x := x₀) radiusCalibration .late d₀ O.Q :=
  O.lateApart

variable {s : ℝ} (hs : 0 < s) (hr : s ≤ (finalCut F p o).Q.cutoff.chart.radius)

local notation "X₁" => ChartRestriction.cut x₀ hs hr
local notation "f₁" => ChartRestriction.maps x₀ hs hr (registeredFactors F p o)
local notation "T₁" => ChartRestriction.markedTable x₀ hs hr S₀ T₀
local notation "H₀" => finalHeads O F p o
local notation "H₁" => ChartRestriction.restrictedHeads x₀ hs hr H₀
local notation "hA₁" => ChartRestriction.restrictedAnalysisCovariance x₀ hs hr (finalActions O F p o)
local notation "hQ₁" => fun j => ChartRestriction.restrictedEmissionCovariance x₀ hs hr (finalCovariance O F p o j)
local notation "hL₁" => ChartRestriction.restrictedLateExclusion x₀ hs hr (finalLateApart O F p o)

/-- The full defect column on the restricted table is the original elementary column. -/
theorem markedCarrierColumn :
    column (x := X₁) (Q := O.Q) (marked T₁) O.analyse O.budget H₁ =
      column (Q := O.Q) (marked T) O.analyse O.budget O.heads :=
  (ChartRestriction.markedOccupiedColumn x₀ hs hr S₀ T₀ O.analyse O.budget H₀).trans
    (PrivateRegistered.same_column T F p o O.analyse O.budget H₀ O.heads)

/-- The restricted table installs exactly the occupied factor of the registered family. -/
theorem markedCarrierOccupied (hO : F.occupied.map = O.occupied.map) :
    occupy (x := X₁) (Q := O.Q) (marked T₁) O.analyse O.budget H₁ hA₁ hQ₁ hL₁ = (f₁).occupied := by
  have hFinal : occupy (Q := O.Q) (marked T₀) O.analyse O.budget H₀
      (finalActions O F p o) (finalCovariance O F p o) (finalLateApart O F p o) = O.occupied.map :=
    PrivateRegistered.same_occupied T F p o O.analyse O.budget H₀ O.heads
      (finalActions O F p o) O.actions (finalCovariance O F p o) O.covariance
      (finalLateApart O F p o) O.lateApart
  have hRestricted := ChartRestriction.markedOccupied x₀ hs hr S₀ T₀ O.analyse O.budget H₀
    (finalActions O F p o) (finalCovariance O F p o) (finalLateApart O F p o)
  exact hRestricted.trans (hFinal.trans hO.symm)

/-- Install the same old and late shifts at the supplied fixed assignment. -/
def markedCarrierInstallation (hO : F.occupied.map = O.occupied.map)
    (K : FixedCompression.Completion (T₁).fixed f₁) :
    MovingInstallation.Inputs (M := FixedCompression.assignment (T₁).fixed K) (Q := O.Q)
      (shifts (x := X₁) (Q := O.Q) (marked T₁) O.analyse O.budget H₁ hA₁ hQ₁ hL₁).completion :=
  OccupiedColumn.Reserve.installation (x := X₁) (f := f₁) (Q := O.Q) (marked T₁)
    O.analyse O.budget H₁ hA₁ hQ₁ hL₁ K (markedCarrierOccupied O F p o hs hr hO)

/-- Every inverse column has the original coefficient analysis on the
restricted table, with the complete marked change of multiplicity. -/
theorem markedCarrierMovingSum (hO : F.occupied.map = O.occupied.map) (j : ℕ) (v : completedHilbert.E) :
    HasSum (fun a : Cell => if a.dyad = j then
      PrivateMovingRows.attachment (T₁).schedule a
        (OccupiedReserve.reindex (T₁) a (O.analyse a (O.Q j v))) else 0)
      ((T₁).fixed.moving ((f₁).occupied.symm (O.Q j v))) := by
  have h := OccupiedColumn.Reserve.marked_moving_sum (x := X₁) (Q := O.Q)
    O.analyse O.budget H₁ hA₁ hQ₁ hL₁ (T₁) j v
  rw [markedCarrierOccupied O F p o hs hr hO] at h
  exact h

end QG.Scalar.Integration.RegisteredReserveInputs
