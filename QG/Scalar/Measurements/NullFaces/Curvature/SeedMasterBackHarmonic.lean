import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAmplitude
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackMetricRead

/-! Cartesian reconstruction of a single physical harmonic. -/

noncomputable section

open QG.ScalarModel QG.Scalar.Laboratory
open QG.ScalarModel.Null (Harmonics ModeIndex sphereGradient sphereHess oddCurl oddHarmonic)

namespace QG.Scalar.Measurements.Stations.SeedMasterAmplitude

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

/-- The covariant angular shift of one physical harmonic. -/
def metricShift (v : SeedMasterAmplitude) (H : Harmonics) (j : ModeIndex)
    (p : FlatFaceRayPoint) : Space3 :=
  (p.1.2^2 * v.shift p.1) •
    (if j.type = .odd then oddCurl (H.atMode j) p.2 else sphereGradient (H.atMode j) p.2)

/-- The angular screen block divided by the squared areal radius. -/
def metricScreen (v : SeedMasterAmplitude) (H : Harmonics) (j : ModeIndex)
    (p : FlatFaceRayPoint) : Mat3 :=
  if j.type = .odd then v.shear p.1 • oddHarmonic (H.atMode j) p.2
  else (2 * v.shear p.1) • sphereHess (H.atMode j) p.2

/-- The metric and scalar from the five physical amplitudes on the signed
areal chart. -/
def metric (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (H : Harmonics) (j : ModeIndex) : Source :=
  seedMasterBackMetric P
    (fun p => v.lapse p.1 * H.atMode j p.2)
    (fun p => v.clock p.1 * H.atMode j p.2)
    (fun p => v.scalar p.1 * H.atMode j p.2)
    (v.metricShift H j) (v.metricScreen H j)

end QG.Scalar.Measurements.Stations.SeedMasterAmplitude
