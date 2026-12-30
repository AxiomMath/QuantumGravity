import QG.Scalar.Measurements.Stations.Readout.StationFoldComparison
import QG.Scalar.Measurements.Stations.Recovery.StationBranchError
import QG.Scalar.Measurements.Stations.Recovery.StationWorkspace

/-! Complete transfer from physical branch vectors with the two actual stocks. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Witness QG.Recognition QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.Scalar.Records (swapLegs)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4200000

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)

local notation "Installed" => B.calibrated sh sectors basis hx
local notation "Logical" => StationRows.Logical k

open QG.Scalar.Records (postChannel postChannel_pull)
open private stationCollected_channel from QG.Scalar.Measurements.Stations.Recovery.StationWorkspace

/-- Branches are already expressed in terminal interaction coordinates.
Only the compact message sphere occurs in the comparison. -/
theorem branchRead (M : Mask) (y : B.idle.E) (J : ↥T.records → Op Y)
    (hJ : IsChannel (B.trialRead sh sectors basis hx y J))
    (Z : ↥T.records → Between k.Message Y)
    (hZ : ∀ X a b, ⟪a,Canonical.Stations.received Installed (W β) M X b⟫_ℂ =
      ∑ r, ⟪Z r a,B.R.right.pull (B.terminalRead sh sectors basis hx r X) (Z r b)⟫_ℂ)
    {η : ℝ} (hη : 0 ≤ η)
    (hClose : ∀ r a, ‖a‖ = 1 → ‖Z r a - J r (B.R.pair x.o (B.encoded a y))‖ ≤ η) :
    ErrorLE (Canonical.Stations.received Installed (W β) M)
      (B.trialRead sh sectors basis hx y J) (Fintype.card (↥T.records) * (2*η)) := by
  obtain ⟨_,F,_,hF⟩ := B.stockMaps sh sectors basis hx T.finish P.time
  let G := fun r => postChannel B.R.right (postChannel B.U.left (F r))
  let V : Iso k.Message Logical := tensorRegisterIso E.outer
  let input := (pairWith (swapLegs B.R) x.o).comp
    ((B.innerInput y).comp V.toContinuousLinearMap)
  let ordinary (r) := (J r).comp input
  have hOrdinary (r) (a : k.Message.E) : ordinary r a = J r (B.R.pair x.o (B.encoded a y)) := by
    change J r (B.R.pair x.o (B.innerInput y (V a))) = _
    rw [B.innerInput_outer]
  have hPull (r) (X : Op (Installed).output) :
      (G r).pull X = B.R.right.pull (B.terminalRead sh sectors basis hx r X) := by
    simp only [G,postChannel_pull,hF]
    rfl
  refine (stationBranchError G Z ordinary (stationCollected_channel Installed (W β) M) hJ
    ?_ ?_ hη ?_).1
  · intro X a b
    simp only [hPull,hZ]
  · intro X a b
    rw [trialRead_entry]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hPull,hOrdinary,hOrdinary,stationVacuum,sandwichEntry,sandwichEntry]
    rfl
  · intro r a ha
    rw [hOrdinary]
    exact hClose r a ha

end StationSharpRows

end QG.Scalar.Measurements.Stations
