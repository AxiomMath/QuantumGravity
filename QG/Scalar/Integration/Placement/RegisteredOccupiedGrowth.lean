import QG.Scalar.Integration.Placement.RegisteredMovingGrowth
import QG.Scalar.Integration.Placement.RegisteredOpeningColumns

/-! The old occupied projection is the entire raised output of the
inverse occupied head. Its transported late resolution identifies
that output with a subspace fixed by the emission unitary. -/

noncomputable section
namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Witness Boson
open QG.Scalar.Binding.MovingCompletion (unitary old_head)
open private late_eq from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalInstallation

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

private theorem fixed_old_sum {c : Constants} {x : Realized c} {b : Radius}
    {p : Body.Calibration b} {P Q : ℕ → Op x.H} {lower : ℕ → ℝ}
    (D : QG.Scalar.Binding.MovingPhysicalInstallation.Data p P Q lower)
    (U : Unitary x.H x.H)
    (hf : ∀ j v, U ((unitary D.completion).symm (Q j v)) = (unitary D.completion).symm (Q j v))
    (v : x.H.E) : U.symm (D.image v) = D.image v := by
  apply U.symm_apply_eq.mpr
  symm
  refine CutGrowth.fixed_sum (P := unitaryOp U) (D.completion.oldSum v) ?_
  intro j
  rw [← old_head]
  change U ((unitary D.completion).symm (D.late.level 0 j (unitary D.completion v))) =
    (unitary D.completion).symm (D.late.level 0 j (unitary D.completion v))
  rw [late_eq D]
  exact hf j _

variable {c : Constants} {n : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration n C τ}
    (O : RegisteredOccupiedInputs D)

set_option quotPrecheck false in
local notation "E" => (elementaryBoundary c).boundary.fock.energy
local notation "M" => QG.Scalar.Binding.OccupiedColumn.shifts D O.analyse O.budget O.heads O.actions O.covariance O.lateApart

theorem RegisteredOccupiedInputs.growth :
    CompletionGrowth E (QG.Scalar.Binding.MovingCompletion.completion (M).completion) :=
  CutGrowth.moving (M) (QG.Scalar.Binding.OccupiedColumn.oldBand D O.analyse O.budget O.heads) O.band

namespace RegisteredOpeningColumns

open QG.Scalar.Microscopic.RadialEmissionBank (factorUnitary)

variable {O} (L : RegisteredOpeningColumns O)

/-- The emission inverse does not raise the order a second time. -/
theorem emission_after_occupied (P : PrincipalFactors c)
    (he : CutGrowth E (unitaryOp (factorUnitary L.bank).symm) (5/3)) :
    CutGrowth E ((show Op completedHilbert from unitaryOp (factorUnitary L.bank).symm) *
      (show Op completedHilbert from unitaryOp O.occupied.map.symm)) (5/3) := by
  refine O.growth.inverse_then he ?_
  exact fixed_old_sum (M) (factorUnitary L.bank)
    (QG.Scalar.Microscopic.PhysicalClockFactor.original_fixed (L.clock P))

end RegisteredOpeningColumns
end QG.Scalar.Integration
