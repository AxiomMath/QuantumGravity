import QG.Scalar.Measurements.Stations.Ward.StationWardList
import QG.Scalar.Measurements.Stations.Ward.StationWardStrip
import QG.Scalar.Measurements.Stations.Ward.StationWardRestriction

/-! Physical annular estimates on an interior spacetime strip. -/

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

/-- The ordinary annular reading uses its field and first time derivative.
For the raised input only the field is needed, on the narrower rectangle. -/
def StationRankCone.StripTests {u v : QuotientPoint → ℝ} (C : StationRankCone D B θ u v H)
    (s l r d A : ℝ) : Prop :=
  ∀ (S : Finset ModeIndex) (P : Finset StationPolarIndex),
    (∀ j ∈ S, j.type = .odd ∨ j.degree < 2) →
    ∀ f, Annular f →
      (∃ W : Profile, ∃ Y : StationCapField C W, C.CutRead f (Y.cut S P) ∧
        Y.wardTimeNormSq S P s l d ≤ A * normAmp (toEnergy c f)^2) ∧
      (∃ W : Profile, ∃ Y : StationCapField C W, C.CutRead (toEnergy c f) (Y.cut S P) ∧
        Y.wardValueNormSq S P s l r ≤ A * normAmp f ^ 2)

/-- The auxiliary cone of height b serves every compact test of radius b/4.
Its physical windows and price precede the mark, angular sets and probes. -/
def StationWardStripEstimates (e : Canonical.Background x) (τ : ℝ) : Prop :=
  ∀ (χ : Test) (hχ : Completion χ), ∃ δ > (0:ℝ),
  ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ D : StationLowDomain e χ τ a,
  ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ ρ in 𝓝[>] (0:ℝ),
    let p : Param := (Real.pi*c.G*η^2,a)
    ∀ B : SeedBox e hχ b τ p, B.r = ρ → StationProbeBox B δ →
    ∀ (R : StationRankBox D B) (H : ∀ θ ∈ closedBall p B.r, Amp → FaceAffineL2 (B.D θ).B),
      (∀ θ hθ, FlightWardOn (B.D θ) hχ θ τ (H θ hθ)) →
      ∃ s l r d : ℝ, StationWardStrip s l (b/4) r d b ∧
      ∃ A > (0:ℝ), ∀ θ hθ, ∃ C : StationRankCone D B θ
        (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) (H θ hθ), C.StripTests s l r d A

end QG.Scalar.Measurements.Stations
