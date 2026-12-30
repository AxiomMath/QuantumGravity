import QG.Scalar.Measurements.Stations.Optics.StationOpticalTerms
import QG.Scalar.Measurements.Stations.Optics.StationOpticalArc
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeInverse
import QG.Scalar.Measurements.Stations.Cells.StationCellConformal

/-! The two physical families at one strength, shape and choice of harmonics. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry (EinsteinFlow)
open QG.Boson Canonical.Null
open Barriers (modes)
open MeasureTheory
open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b d τ ε : ℝ} {p θ : Param}

/-- Data retained before the two norm comparisons. -/
structure StationProbeBox (B : SeedBox e hχ b τ p) (cap : ℝ) where
  family : ∀ θ ∈ closedBall p B.r, StationEnergyFamily (B.D θ) true
  control : ∀ θ ∈ closedBall p B.r, StationConeControl (B.D θ)
  kernel : ∀ θ ∈ closedBall p B.r, StationSourceKernel (B.D θ)
  size : ∀ θ ∈ closedBall p B.r, xNorm 6 (energyData c (B.z θ)) < cap
  strip : ∀ θ ∈ closedBall p B.r, Canonical.Regular e (stripHistory (B.z θ) τ)
  signed : ∀ θ hθ, let W := family θ hθ
    ∃ (P : SeedDiamondRawInputs e (B.z θ) τ b) (hz : Seed c χ θ (B.z θ)),
      P.realize hχ hz = B.D θ ∧ ∀ J : StationCompactSource (B.D θ),
        ∃ U : SeedMasterMove P hχ hz (W.A J.slab-W.R J.slab), ∀ H, W.read H J.val = U.read H
  comparison : ∀ θ hθ, let W := family θ hθ
    ∀ C ≥ B.C, W.comparison C →
      ∃ V : Inverse modes (B.D θ) true C, V.read = W.read modes ∧
        (∀ J : StationCompactSource (B.D θ), V.f (V.read J.val) =ᵐ[volume] W.incident J) ∧
        (∀ F, ¬completed (B.D θ).B F → V.f F = 0) ∧ StationWaveReading V (stationProbeFace (B.D θ))

/-- The chart built at shape a is independent of the subsequent
choices b, η and r. Both positive families are kept before the cap C. -/
structure StationOpticalPair (B : SeedBox e hχ b τ p)
    (d ε cap : ℝ) (O : Set Param) (F : Param × QuotientPoint → QuotientPoint) where
  large : SeedBox e hχ d τ p
  same : large.r = B.r
  patch : StationOpticalDomain e χ τ ε O F
  covers : closedBall p B.r ⊆ O
  small : StationProbeBox B cap
  outer : StationProbeBox large cap
  time : 4*b < τ
  lengths : b < d ∧ 2*d < ε
  incoming : ∀ θ ∈ closedBall p B.r, ∀ {q : ℝ} (D : Diamond e q (B.z θ)),
    D.slab = Ioo (-τ) τ → Nonempty (StationEquatorFamily D)
  vacuum : ∃ D : Diamond e b 0, HEq D (B.D (0,p.2)) ∧
    ∀ C ≥ B.C, Nonempty (Inverse modes D false C)

/-- The physical equalities for the analytic annulus. The affine
normalization and the three geometric fields use the actual development. -/
def StationCellCore.optical (Z : StationCellCore) (B : SeedBox e hχ b τ p)
    (I : Band) (F : Param × QuotientPoint → QuotientPoint) : Prop :=
  ∀ θ ∈ closedBall p B.r,
    let X := Z.conformal c.G b θ
    let f := fun q => F (θ,q)
    let k := stationCellParam c.G b (θ,0,0)
    (∀ s ∈ Icc I.A I.B, X s ∈ Ioo 0 b ∧
      (B.D θ).affine (stationOpticalRadius e (B.z θ) f (b-X s,X s)) = s) ∧
    ∀ r ∈ Ioo (X I.A) (X I.B), ∀ᶠ t in 𝓝 (b-r), let a := ((k.1.2,r),t)
      Z.factor a = stationOpticalFactor e (B.z θ) f (t,r) ∧
      Z.area a = stationOpticalRadius e (B.z θ) f (t,r) ∧
      Z.mass a = stationOpticalMass e (B.z θ) f (t,r)

end QG.Scalar.Measurements.Stations
