import QG.Scalar.Integration.Experiments.RegisteredMarkedOccupied
import QG.Scalar.Integration.Emission.RegisteredReserveSeparation
import QG.Scalar.Integration.Placement.RegisteredOpeningActions

/-! Separation on the slow localized table. Both columns retain the original Q, its entire
unused complement and the same angle. -/

noncomputable section
namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH Witness Boson Recognition
open Canonical.EmissionCovariance (Data)
open QG.Scalar.Microscopic.PhysicalSecondColumns (AdmittedRead dyad defect)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs physicalLevels)
open QG.Scalar.Microscopic.PhysicalClockFactor (ColumnInputs Inputs)

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {τ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table S n}

local notation "D" => QG.Scalar.Binding.OccupiedReserve.marked T

/-- Data on the common Fock carrier. The full dyad identity is
`PhysicalEmissionHeads.factorInputs_head_on_dyad` for the actual bank. The two source
ranges include all the unused states. -/
structure Opening (O : RegisteredReserveInputs (.marked T)) where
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

namespace Opening

variable {O : RegisteredReserveInputs (.marked T)} (L : Opening O)
    (P : PrincipalFactors c)

def columns : ColumnInputs L.bank (O.stopped P) where
  defect := defect L.read O.project L.ranges
  apart := O.heads.apart
  secondApart := QG.Scalar.Microscopic.PhysicalSecondColumns.secondApart L.read O.project L.ranges
  enclosed := QG.Scalar.Microscopic.PhysicalSecondColumns.enclosed L.read O.project L.ranges
  targetHead := QG.Scalar.Microscopic.PhysicalSecondColumns.targetHead L.read O.project L.ranges L.onDyad
  occupiedTarget := RegisteredEmission.Reserve.occupied_radial (D) O.analyse O.budget O.heads O.actions
    O.covariance O.lateApart O.scalar L.sources true 0
  originalSource := RegisteredEmission.Reserve.original_source (D) O.analyse O.budget O.heads O.actions
    O.covariance O.lateApart L.generators
  originalTarget j d i v := RegisteredEmission.Reserve.original_radial (D) O.analyse O.budget O.heads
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
    U (T.fixed.fixed v) = T.fixed.fixed v ∧ U.symm (T.fixed.fixed v) = T.fixed.fixed v :=
  RegisteredEmission.Reserve.clock_fixed (D) (L.clock P) O.fixed v

theorem emission_fixed (v : completedHilbert.E) :
    let U := QG.Scalar.Microscopic.RadialEmissionBank.factorUnitary L.bank
    U (T.fixed.fixed v) = T.fixed.fixed v ∧ U.symm (T.fixed.fixed v) = T.fixed.fixed v :=
  RegisteredEmission.Reserve.emission_fixed L.generators (D) v

theorem reserveActions (j : ℕ) :
    Data (x := (elementaryInputs c).witness) ((L.clock P).defect j).reserve :=
  registeredReserveActions (S := L.sources) (j := j) (O.covariance j) (L.ranges j)

theorem secondActions
    (admitted : ∀ j, Data (x := (elementaryInputs c).witness) (L.read.column j)) (j : ℕ) :
    Data (x := (elementaryInputs c).witness) ((L.clock P).defect j).second :=
  QG.Scalar.Binding.OccupiedCovariance.second _ (O.covariance j) (admitted j) (L.reserveActions P j)

/-- After choosing the angular spectral measure, only the admitted
read and the two compressed real multipliers require action laws. -/
theorem clockActions
    (admitted : ∀ j, Data (x := (elementaryInputs c).witness) (L.read.column j))
    (cosine : ∀ j, Data (x := (elementaryInputs c).witness)
      ((L.resolution j).bounded (fun t => (Real.cos (L.angle t) : ℂ)) * O.Q j))
    (sine : ∀ j, Data (x := (elementaryInputs c).witness)
      ((L.resolution j).bounded (fun t => (Real.sin (L.angle t) : ℂ)) * O.Q j)) :
    QG.Scalar.Microscopic.PhysicalClockFactor.Actions (L.clock P) where
  second := L.secondActions P admitted
  cosine := cosine
  sine := sine
  occupiedMomentum := O.momentum

end Opening
end QG.Scalar.Integration.Marked
