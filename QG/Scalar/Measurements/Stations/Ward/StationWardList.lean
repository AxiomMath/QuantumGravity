import QG.Scalar.Measurements.Stations.Ward.StationWardModes
import QG.Scalar.Measurements.Stations.Rays.StationCutCurved

/-! Local cut and spacetime norms of a physical field in a finite angular list. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

variable {u v : QuotientPoint → ℝ} {C : StationRankCone D B θ u v H} {G : Profile}

namespace StationCapField

def wardCut (Y : StationCapField C G) (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (r : ℝ) : StationCutList r S P :=
  stationCutJoin S P
    (fun j => stationCutMode r (order true j) (fun x => Y.scalar j (0,x))
      (fun x => stationWaveTime (Y.scalar j) 1 (0,x)))
    (fun m i => stationCutMode r m.1.val (fun x => Y.polar m (0,x) i)
      (fun x => Y.polarMomentum m x i))

def wardInitial (Y : StationCapField C G) (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (r : ℝ) : ℝ :=
  (∑ j ∈ S, stationWardInitial (stationCapMass u (order true j)) (fun _ : Unit => Y.scalar j) r) +
    ∑ m ∈ P, stationWardInitial (stationCapMass u m.1.val) (fun i q => Y.polar m q i) r

def wardTimeNormSq (Y : StationCapField C G) (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (s l d : ℝ) : ℝ :=
  (∑ j ∈ S, stationWardTimeNormSq (fun _ : Unit => Y.scalar j) s l d) +
    ∑ m ∈ P, stationWardTimeNormSq (fun i q => Y.polar m q i) s l d

def wardValueNormSq (Y : StationCapField C G) (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (s l r : ℝ) : ℝ :=
  (∑ j ∈ S, stationWardValueNormSq (fun _ : Unit => Y.scalar j) s l r) +
    ∑ m ∈ P, stationWardValueNormSq (fun i q => Y.polar m q i) s l r

end StationCapField

end QG.Scalar.Measurements.Stations
