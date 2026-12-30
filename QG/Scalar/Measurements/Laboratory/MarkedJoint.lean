import QG.Scalar.Integration.Experiments.RegisteredMarkedOrders
import QG.Scalar.Integration.Emission.RegisteredPolygonShift
import QG.Scalar.Integration.Placement.RegisteredInstalledOrders

/-! Joint spectral sublevels for the final marked late word. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation QG.Scalar.Integration QG.Scalar.Integration.Marked
open RegisteredClockBlocks (ofClock)
open RegisteredEmission (AllDepths PolygonCopies)
open QG.Scalar.Binding.GlobalTableSpectrum (floor)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {N : ℕ} {τ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table S N} {O : RegisteredReserveInputs (.marked T)}
    (L : QG.Scalar.Integration.Marked.Opening O) (H : L.Bounds) (P : PrincipalFactors c)

local notation "F" => L.family H P
local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
local notation "J₀" => completedSectors.jointEnergy c.hbar 1

/-- The marked final late word fixes the excess-count sector, so its
ordinary energy bounds also give joint spectral sublevel bounds. -/
theorem marked_jointGrowth {axes : WeightedAxes} {m : ℕ → ℕ}
    (p : CutPlan (F).finalLaws axes m) (o : OperatingData completedHilbert)
    {C₀ K : ℝ} (hK : 17 ≤ K) (depths : AllDepths C₀ K N)
    (hn : 5 * ((floor N : ℝ) + 1/2)^4 ≤ r N) (copies : PolygonCopies L.generators C₀ N)
    {J : ℝ} (d : Canonical.BH.HighClock (finalCut F p o) (registeredFactors F p o) J)
    (carrier : (ofClock F p o d).OnCarrier P.placement)
    (head : O.Q = (ofClock F p o d).Q P.placement.map) :
    CutGrowth J₀ (unitaryOp (finalLateMap F)) 5 ∧
      CutGrowth J₀ (unitaryOp (finalLateMap F).symm) (5/3 * 5) := by
  have hFloor := RegisteredOpeningColumns.openingFloor hn (le_refl N)
  obtain ⟨shift, adj⟩ := copies.shiftCuts ((by norm_num : (9 : ℝ) ≤ 12).trans hFloor) depths
  obtain ⟨growth, _⟩ := L.lateGrowth H P hK depths copies.tuples shift adj
  obtain ⟨b, hb, hc⟩ := carrier.number head
  have fixed : FixesExcess F 5 := by
    simpa only [show max 5 3 = (5 : ℕ) from rfl] using
      L.count_budget H P (l := 3) hb hc copies.tuples depths
  obtain ⟨M, hM, hFix⟩ := fixed
  have hFinal (v : completedHilbert.E) (hv : ExcessCount X 5 M v) : finalLateMap F v = v := by
    obtain ⟨hBinding, hOccupied, hRotation, hEmission⟩ := hFix v hv
    change (F).binding.map ((F).clockRotation.map.symm ((F).occupied.map ((F).emission.map v))) = v
    rw [hEmission, hOccupied, (F).clockRotation.map.symm_apply_eq.mpr hRotation.symm, hBinding]
  have hInverse (v : completedHilbert.E) (hv : ExcessCount X 5 M v) : (finalLateMap F).symm v = v :=
    (finalLateMap F).symm_apply_eq.mpr (hFinal v hv).symm
  have hOrder : (1 : ℕ) ≤ 5 := by decide
  have hForward := CutGrowth.joint (x := X) growth.final le_rfl hOrder hM hFinal
  rw [one_mul] at hForward
  exact ⟨hForward, CutGrowth.joint (x := X) growth.finalInverse (by norm_num) hOrder hM hInverse⟩

end QG.Scalar.Measurements.Laboratory
