import QG.Scalar.Integration.Placement.RegisteredOccupiedInputs
import QG.Scalar.Integration.Placement.RegisteredOccupiedSeparation
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalEmissionHeads

/-! Complete both columns before forming the final law. The old column uses the occupied
cells. The contraction and its physical 8r complement are moved together into the
corresponding 16r head. -/

noncomputable section

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Witness Boson Recognition
open QG.Scalar.Microscopic.PhysicalSecondColumns (AdmittedRead dyad defect)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs physicalLevels)
open QG.Scalar.Microscopic.PhysicalClockFactor (ColumnInputs Inputs)

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration n C τ}

/-- Data on the common Fock carrier. The full dyad identity is
`PhysicalEmissionHeads.factorInputs_head_on_dyad` for the actual bank. The two source
ranges include all the unused states. -/
structure RegisteredOpeningColumns (O : RegisteredOccupiedInputs D) where
  sources : PhysicalSources (elementaryInputs c).witness
  bank : FactorInputs sources
  generators : QG.Scalar.Microscopic.OpeningOccupiedRestrictions.AdmittedEnclosure bank
  ranges : ∀ j, (sources.source (false, j)).space = (O.Q j).range
  onDyad : ∀ j, (physicalLevels sources true).level 0 j * bank.head = bank.head * dyad bank j
  read : AdmittedRead O.Q generators
  resolution : ℕ → Spectral completedHilbert QG.Scalar.Microscopic.PhysicalClockFactor.Label
  angle : QG.Scalar.Microscopic.PhysicalClockFactor.Label → ℝ
  cosineBorel : IsBoundedBorel (fun t => (Real.cos (angle t) : ℂ))
  sineBorel : IsBoundedBorel (fun t => (Real.sin (angle t) : ℂ))
  reduces : ∀ j U, MeasurableSet U → Commute (O.Q j) ((resolution j).P U)

namespace RegisteredOpeningColumns

variable {O : RegisteredOccupiedInputs D} (L : RegisteredOpeningColumns O)
    (P : PrincipalFactors c)

def columns : ColumnInputs L.bank (O.stopped P) where
  defect := defect L.read O.project L.ranges
  apart := O.heads.apart
  secondApart := QG.Scalar.Microscopic.PhysicalSecondColumns.secondApart L.read O.project L.ranges
  enclosed := QG.Scalar.Microscopic.PhysicalSecondColumns.enclosed L.read O.project L.ranges
  targetHead := QG.Scalar.Microscopic.PhysicalSecondColumns.targetHead L.read O.project L.ranges L.onDyad
  occupiedTarget := RegisteredEmission.occupied_radial D O.analyse O.budget O.heads O.actions
    O.covariance O.lateApart O.scalar L.sources true 0
  originalSource := RegisteredEmission.original_source D O.analyse O.budget O.heads O.actions
    O.covariance O.lateApart L.generators
  originalTarget j d i v := RegisteredEmission.original_radial D O.analyse O.budget O.heads
    O.actions O.covariance O.lateApart L.sources true d i j v

def clock : Inputs L.bank (O.stopped P) where
  toColumnInputs := L.columns P
  resolution := L.resolution
  angle := L.angle
  cosineBorel := L.cosineBorel
  sineBorel := L.sineBorel
  reduces := L.reduces

theorem heads (j : ℕ) :
    let T := (L.clock P).defect j
    T.source = O.Q j ∧ T.admitted = L.read.column j ∧
      L.bank.source.level 0 (j, false) = T.reserve * T.reserve.adjoint ∧
      L.bank.source.level 0 (j, true) * T.admitted = T.admitted := by
  refine ⟨rfl, rfl, ?_, QG.Scalar.Microscopic.PhysicalSecondColumns.clockHead L.read j⟩
  rw [L.bank.defectLevel]
  exact QG.Scalar.Microscopic.PhysicalSecondColumns.reserve_head (S := L.sources)
    (O.Q j) (O.project j) j (L.ranges j)

theorem clock_fixed (v : completedHilbert.E) :
    let U := QG.Scalar.Microscopic.PhysicalClockFactor.unitary (L.clock P)
    U (D.fixed.fixed v) = D.fixed.fixed v ∧ U.symm (D.fixed.fixed v) = D.fixed.fixed v :=
  RegisteredEmission.clock_fixed D (L.clock P) O.fixed v

theorem emission_fixed (v : completedHilbert.E) :
    let U := QG.Scalar.Microscopic.RadialEmissionBank.factorUnitary L.bank
    U (D.fixed.fixed v) = D.fixed.fixed v ∧ U.symm (D.fixed.fixed v) = D.fixed.fixed v :=
  RegisteredEmission.emission_fixed L.generators D v

end RegisteredOpeningColumns
end QG.Scalar.Integration
