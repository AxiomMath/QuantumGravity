import QG.Scalar.Fields.Newton.Cubic.NewtonCubicShell
import QG.Scalar.Dynamics.Radiation.Profiles.BroadCubic

/-! The reference compression uses the same annular contact and both averages
as the actual row, with a count plateau covering the entire energy window. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) {D : ℝ} (hD : 0 ≤ D)

def broadReferenceRow : ℕ → Op completedHilbert :=
  (idealColourCut_reference_rows C (ramp c) (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2 w completedSectors D hD).choose

theorem broad_reference_row (i : ℕ) :
    IdealColourCutRow C (ramp c) (profile c) w completedSectors D i
      (idealColourCutReferenceCap w D i) (idealColourCutReferenceProfile w D i)
      (broadReferenceRow C w hD i) :=
  (idealColourCut_reference_rows C (ramp c) (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2 w completedSectors D hD).choose_spec i

def broadReference (i : ℕ) : Op completedHilbert :=
  idealColourCutShell w completedSectors i (broadReferenceRow C w hD i)

end QG.Scalar.Dynamics.Radiation
