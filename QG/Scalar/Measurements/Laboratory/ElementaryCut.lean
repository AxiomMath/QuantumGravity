import QG.Scalar.Integration.Experiments.RegisteredCommonChart
import QG.Scalar.Scattering.RadialRegistration

/-! The ordinary laboratory is built on the elementary boundary.
A later registration retains its Hilbert space and free generators. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Witness Boson QG.Scalar.Integration QG.Approximation
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

abbrev baseField (c : Constants) : Field (base c) :=
  Fields.fieldAt (base c) (lateShear c) completedSectors whiteBasis rfl

/-- Data of an arbitrary continuation to the smaller final chart. -/
structure Registration (c : Constants) where
  r₀ : ℝ
  cap : ℝ
  horizon : ℝ
  D : RegisteredSlab c r₀ cap horizon
  Y : WeightedAxes
  m : ℕ → ℕ
  F : FactorFamily (elementaryBoundary c)
  p : CutPlan F.finalLaws Y m
  o : OperatingData completedHilbert

namespace Registration
variable {c : Constants} (r : Registration c)

abbrev x := r.D.final r.F r.p r.o

abbrev field : Field r.x := r.D.field r.F r.p r.o

abbrev factors : Factors r.x := r.D.factors r.F r.p r.o

theorem ordinary : r.field.freeΦ = (baseField c).freeΦ := rfl

theorem fock : r.x.F = (base c).F := rfl

end Registration

end QG.Scalar.Measurements.Laboratory
