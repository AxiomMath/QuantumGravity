import QG.Scalar.Integration.Placement.RegisteredBindingGrowth
import QG.Scalar.Integration.Placement.RegisteredOccupiedGrowth
import QG.Scalar.Integration.Emission.RegisteredEmissionGrowth
import QG.Scalar.Integration.Placement.RegisteredRotationGrowth
import QG.Scalar.Integration.Placement.RegisteredEightMaps

/-! Endpoint sublevel bounds for the actual ordered late maps. There
are two rises to protect in the final inverse and one in the stopped
inverse. The relative change is estimated in both directions. -/

noncomputable section
open Set
namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Witness Boson
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {b : ElementaryBoundary c}

abbrev finalLateMap (F : FactorFamily b) : Unitary b.H b.H :=
  ((F.emission.map.trans F.occupied.map).trans F.clockRotation.map.symm).trans F.binding.map

abbrev stoppedLateMap (F : FactorFamily b) : Unitary b.H b.H :=
  F.occupied.map.trans F.binding.map

structure RegisteredLateGrowth (F : FactorFamily b) : Prop where
  final : CutGrowth b.boundary.fock.energy (unitaryOp (finalLateMap F)) 1
  stopped : CutGrowth b.boundary.fock.energy (unitaryOp (stoppedLateMap F)) 1
  finalInverse : CutGrowth b.boundary.fock.energy (unitaryOp (finalLateMap F).symm) (5/3)
  stoppedInverse : CutGrowth b.boundary.fock.energy (unitaryOp (stoppedLateMap F).symm) (5/3)
  relative : CutGrowth b.boundary.fock.energy (unitaryOp F.relative.map) (5/3)
  reverse : CutGrowth b.boundary.fock.energy (unitaryOp F.relative.map.symm) (5/3)
  individual : ∀ U ∈ [F.binding.map, F.occupied.map, F.clockRotation.map, F.emission.map],
    CutGrowth b.boundary.fock.energy (unitaryOp U) 1 ∧
    CutGrowth b.boundary.fock.energy (unitaryOp U.symm) (5/3)

open QG.Scalar.Binding.BindingCompletion (Data unitary)

private theorem assembleLate (F : FactorFamily b) {B₀ O₀ Y₀ : Data b.H}
    (hB : CompletionGrowth b.boundary.fock.energy B₀)
    (hO : CompletionGrowth b.boundary.fock.energy O₀)
    (hY : CompletionGrowth b.boundary.fock.energy Y₀)
    (eB : F.binding.map = unitary B₀) (eO : F.occupied.map = unitary O₀)
    (eY : F.emission.map = unitary Y₀)
    (hR : CutGrowth b.boundary.fock.energy (unitaryOp F.clockRotation.map) 1)
    (hR' : CutGrowth b.boundary.fock.energy (unitaryOp F.clockRotation.map.symm) 1)
    (hYX : CutGrowth b.boundary.fock.energy
      (unitaryOp (unitary Y₀).symm * unitaryOp (unitary O₀).symm) (5 / 3))
    (fixedFinal : ∀ v, (unitary Y₀).symm ((unitary O₀).symm (F.clockRotation.map (B₀.fixed v))) =
      B₀.fixed v)
    (fixedStopped : ∀ v, (unitary O₀).symm (B₀.fixed v) = B₀.fixed v) :
    RegisteredLateGrowth F := by
  have h₅ : (0 : ℝ) ≤ 5 / 3 := by norm_num
  have forward := hR'.after (hO.forward.after hY.forward zero_le_one) zero_le_one
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [finalLateMap, eB, eO, eY]
    exact hB.forward.after forward zero_le_one
  · simp only [stoppedLateMap, eB, eO]
    exact hB.forward.after hO.forward zero_le_one
  · simp only [finalLateMap, eB, eO, eY]
    exact hB.inverse_then (hYX.before hR h₅) fixedFinal
  · simp only [stoppedLateMap, eB, eO]
    exact hB.inverse_then hO.inverse fixedStopped
  · rw [show unitaryOp F.relative.map =
      (unitaryOp (unitary Y₀).symm * unitaryOp (unitary O₀).symm) *
        (unitaryOp F.clockRotation.map * unitaryOp (unitary O₀)) by
      rw [← eO, ← eY]
      exact ContinuousLinearMap.ext fun _ => rfl]
    exact hYX.before (hR.after hO.forward zero_le_one) h₅
  · rw [show unitaryOp F.relative.map.symm =
      unitaryOp (unitary O₀).symm *
        (unitaryOp F.clockRotation.map.symm * (unitaryOp (unitary O₀) * unitaryOp (unitary Y₀))) by
      rw [← eO, ← eY]
      exact ContinuousLinearMap.ext fun _ => rfl]
    exact hO.inverse.before forward h₅
  · intro U hU
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl | rfl | rfl
    · rw [eB]
      exact ⟨hB.forward, hB.inverse⟩
    · rw [eO]
      exact ⟨hO.forward, hO.inverse⟩
    · exact ⟨hR, hR'.mono (by norm_num)⟩
    · rw [eY]
      exact ⟨hY.forward, hY.inverse⟩

namespace RegisteredOpeningColumns

variable {n : ℕ} {C τ K : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration n C τ}
    {O : RegisteredOccupiedInputs D} (L : RegisteredOpeningColumns O)
    (H : L.Bounds) (P : PrincipalFactors c)

set_option quotPrecheck false in
local notation "E" => (elementaryBoundary c).boundary.fock.energy

theorem lateGrowth (hK : 17 ≤ K)
    (admitted : ∀ j v, (E).P
      (Icc (c.mass * r j / 10) (c.mass * (K * r j ^ (5 / 3 : ℝ))))
      (L.bank.source.level 0 (j, true) v) = L.bank.source.level 0 (j, true) v)
    (source : ShiftGrowth E L.bank.source.shift) :
    RegisteredLateGrowth (L.family H P) := by
  have hB := CutGrowth.binding
    (QG.Scalar.Binding.BindingPhysicalChains.inputs D.fixed D.physicalSymmetries D.headApart)
  have hO := O.growth
  have hY := CutGrowth.emission L.bank L.onDyad hK admitted source
  have hm : 0 < c.mass := mass_pos
  obtain ⟨hR, hR'⟩ := CutGrowth.rotation (L.clock P)
    (a := c.mass * O.band.lower) (b := c.mass * O.band.upper)
    (mul_pos hm O.band.lower_pos)
    (mul_le_mul_of_nonneg_left O.band.lower_le_upper hm.le) O.band.fixes
  have hYX := L.emission_after_occupied P hY.inverse
  refine assembleLate (L.family H P) hB hO hY rfl rfl rfl hR hR' hYX ?_ ?_
  · intro v
    change (QG.Scalar.Microscopic.RadialEmissionBank.factorUnitary L.bank).symm
      (O.occupied.map.symm (QG.Scalar.Microscopic.PhysicalClockFactor.unitary (L.clock P) (D.fixed.fixed v))) =
        D.fixed.fixed v
    rw [(L.clock_fixed P v).1, (O.occupied_fixed v).2, (L.emission_fixed v).2]
  · exact fun v => (O.occupied_fixed v).2

end RegisteredOpeningColumns
end QG.Scalar.Integration
