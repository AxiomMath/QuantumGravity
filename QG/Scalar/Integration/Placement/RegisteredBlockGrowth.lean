import QG.Scalar.Integration.ClockLines.RegisteredCarrierShell
import QG.Scalar.Integration.Experiments.RegisteredMarkedExcess
import QG.Scalar.Integration.Emission.RegisteredPolygonShift
import QG.Scalar.Integration.Experiments.RegisteredTableBounds

/-! Joint spectral sublevel bounds for the marked late words on the original blocks. -/

noncomputable section

namespace QG.Scalar.Integration.Marked.Opening

open ScalarModel ScalarModel.BH Witness Boson
open RegisteredEmission (PolygonCopies)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {c : Constants} {N : ℕ} {τ : ℝ}
    {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table sched N} {O : RegisteredReserveInputs (.marked T)}
    (L : Opening O) (H : L.Bounds) (P : PrincipalFactors c)

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
local notation "F" => L.family H P
local notation "E" => completedSectors.jointEnergy c.hbar 1

/-- The carrier count and the ordinary energy bounds give joint sublevel
bounds for the final, stopped and relative maps in both directions. -/
theorem blockGrowth {K Khead : ℝ} (hK : 17 ≤ K) (prices : TableBounds T K Khead)
    (copies : PolygonCopies L.generators (max 22 sched.C) N) (Zb : RegisteredClockBlocks)
    (carrier : Zb.OnCarrier P.placement) (head : O.Q = Zb.Q P.placement.map) :
    CutGrowth E (unitaryOp (finalLateMap F)) 5 ∧
      CutGrowth E (unitaryOp (finalLateMap F).symm) (5/3 * 5) ∧
      CutGrowth E (unitaryOp (stoppedLateMap F)) 5 ∧
      CutGrowth E (unitaryOp (stoppedLateMap F).symm) (5/3 * 5) ∧
      CutGrowth E (unitaryOp (F).relative.map) (5/3 * 5) ∧
      CutGrowth E (unitaryOp (F).relative.map.symm) (5/3 * 5) := by
  have hFloor : 9 ≤ r N := calc
    _ ≤ r 4 := by norm_num [r]
    _ ≤ r N := pow_le_pow_right₀ (by norm_num) prices.floor
  obtain ⟨shift, adj⟩ := copies.shiftCuts hFloor prices.depths
  obtain ⟨growth, _⟩ := L.lateGrowth H P hK prices.depths copies.tuples shift adj
  obtain ⟨b, hb, hc⟩ := carrier.number head
  obtain ⟨M, hM, hFix⟩ := L.count_budget H P (l := 3) hb hc copies.tuples prices.depths
  have hFinal (v : completedHilbert.E) (hv : ExcessCount X 5 M v) : finalLateMap F v = v := by
    obtain ⟨hBinding, hOccupied, hRotation, hEmission⟩ := hFix v hv
    change (F).binding.map ((F).clockRotation.map.symm ((F).occupied.map ((F).emission.map v))) = v
    rw [hEmission, hOccupied, (F).clockRotation.map.symm_apply_eq.mpr hRotation.symm, hBinding]
  have hStopped (v : completedHilbert.E) (hv : ExcessCount X 5 M v) : stoppedLateMap F v = v := by
    obtain ⟨hBinding, hOccupied, _, _⟩ := hFix v hv
    exact (congrArg (F).binding.map hOccupied).trans hBinding
  have hRelative (v : completedHilbert.E) (hv : ExcessCount X 5 M v) : (F).relative.map v = v := by
    obtain ⟨_, hOccupied, hRotation, hEmission⟩ := hFix v hv
    change (F).emission.map.symm ((F).occupied.map.symm
      ((F).clockRotation.map ((F).occupied.map v))) = v
    rw [hOccupied, hRotation, (F).occupied.map.symm_apply_eq.mpr hOccupied.symm,
      (F).emission.map.symm_apply_eq.mpr hEmission.symm]
  have hSymm {U : Unitary completedHilbert completedHilbert}
      (hU : ∀ v, ExcessCount X 5 M v → U v = v) :
      ∀ v, ExcessCount X 5 M v → U.symm v = v :=
    fun v hv => U.symm_apply_eq.mpr (hU v hv).symm
  have hOrder : (1 : ℕ) ≤ 5 := by decide
  have hDirect {U : Unitary completedHilbert completedHilbert}
      (hU : CutGrowth (X).F.energy (unitaryOp U) 1)
      (fixed : ∀ v, ExcessCount X 5 M v → U v = v) :
      CutGrowth E (unitaryOp U) 5 := by
    have h := CutGrowth.joint (x := X) hU le_rfl hOrder hM fixed
    rw [one_mul] at h
    exact h
  have hFiveThirds {U : Unitary completedHilbert completedHilbert}
      (hU : CutGrowth (X).F.energy (unitaryOp U) (5/3))
      (fixed : ∀ v, ExcessCount X 5 M v → U v = v) :
      CutGrowth E (unitaryOp U) (5/3 * 5) :=
    CutGrowth.joint (x := X) hU (by norm_num) hOrder hM fixed
  exact ⟨hDirect growth.final hFinal, hFiveThirds growth.finalInverse (hSymm hFinal),
    hDirect growth.stopped hStopped, hFiveThirds growth.stoppedInverse (hSymm hStopped),
    hFiveThirds growth.relative hRelative, hFiveThirds growth.reverse (hSymm hRelative)⟩

end QG.Scalar.Integration.Marked.Opening
