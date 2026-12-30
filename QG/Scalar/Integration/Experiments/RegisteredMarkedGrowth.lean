import QG.Scalar.Integration.Experiments.RegisteredMarkedFamily
import QG.Scalar.Integration.Placement.RegisteredLateGrowth

/-! `sp:V:graphs` and last two factors. Keep the admitted and radial summands in the same
bank. Emission fixes the raised occupied head, so the inverse of their product pays one
exponent 5/3. -/

noncomputable section

open Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Witness Boson
open QG.Scalar.Microscopic.RadialEmissionBank (factorUnitary)
open private fixed_old_sum from QG.Scalar.Integration.Placement.RegisteredOccupiedGrowth
open private assembleLate from QG.Scalar.Integration.Placement.RegisteredLateGrowth
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {τ K C₀ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table S n} (O : RegisteredReserveInputs (.marked T))

set_option quotPrecheck false in
local notation "E" => (elementaryBoundary c).boundary.fock.energy
local notation "M" => QG.Scalar.Binding.OccupiedColumn.Reserve.shifts (QG.Scalar.Binding.OccupiedReserve.marked T) O.analyse O.budget
  O.heads O.actions O.covariance O.lateApart

theorem RegisteredReserveInputs.growth :
    CompletionGrowth E (QG.Scalar.Binding.MovingCompletion.completion (M).completion) :=
  CutGrowth.moving (M) (QG.Scalar.Binding.OccupiedColumn.Reserve.oldBand (.marked T) O.analyse O.budget O.heads)
    O.band

namespace Marked.Opening

variable {O} (L : Opening O)

theorem emission_after_occupied (P : PrincipalFactors c)
    (he : CutGrowth E (unitaryOp (factorUnitary L.bank).symm) (5/3)) :
    CutGrowth E ((show Op completedHilbert from unitaryOp (factorUnitary L.bank).symm) *
      (show Op completedHilbert from unitaryOp O.occupied.map.symm)) (5/3) := by
  refine O.growth.inverse_then he ?_
  exact fixed_old_sum (M) (factorUnitary L.bank)
    (QG.Scalar.Microscopic.PhysicalClockFactor.original_fixed (L.clock P))

/-- Test the physical tuples and the two admitted shift differences at
the original floor. The radial part of each shift is automatic. -/
theorem lateGrowth (H : L.Bounds) (P : PrincipalFactors c)
    (hK : 17 ≤ K) (h : RegisteredEmission.AllDepths C₀ K n)
    (tuples : RegisteredEmission.PhysicalTuples (elementaryInputs c).witness C₀ n
      L.generators.generators)
    (shift : CutGrowth.AdmittedCut L.bank L.bank.source.shift.toContinuousLinearMap)
    (adj : CutGrowth.AdmittedCut L.bank L.bank.source.shift.toContinuousLinearMap.adjoint) :
    RegisteredLateGrowth (L.family H P) ∧
      CompletionGrowth E (QG.Scalar.Microscopic.RadialEmissionBank.completion L.bank) := by
  have hB := CutGrowth.binding T.chains
  have hY := CutGrowth.emission L.bank L.onDyad hK (h L.generators tuples 0)
    (CutGrowth.mixed L.bank shift adj)
  have hm : 0 < c.mass := mass_pos
  obtain ⟨hR, hR'⟩ := CutGrowth.rotation (L.clock P)
    (a := c.mass * O.band.lower) (b := c.mass * O.band.upper)
    (mul_pos hm O.band.lower_pos)
    (mul_le_mul_of_nonneg_left O.band.lower_le_upper hm.le) O.band.fixes
  have hYX := L.emission_after_occupied P hY.inverse
  refine ⟨assembleLate (L.family H P) hB O.growth hY rfl rfl rfl hR hR' hYX ?_ ?_, hY⟩
  · intro v
    change (factorUnitary L.bank).symm
      (O.occupied.map.symm (QG.Scalar.Microscopic.PhysicalClockFactor.unitary (L.clock P) (T.fixed.fixed v))) =
        T.fixed.fixed v
    have hO : O.occupied.map.symm (T.fixed.fixed v) = T.fixed.fixed v := (O.occupied_fixed v).2
    rw [(L.clock_fixed P v).1, hO, (L.emission_fixed v).2]
  · exact fun v => (O.occupied_fixed v).2

end Marked.Opening
end QG.Scalar.Integration
