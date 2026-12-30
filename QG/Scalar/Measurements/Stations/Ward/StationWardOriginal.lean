import QG.Scalar.Fields.Flight.Ward.FlightFrameWardEven
import QG.Scalar.Measurements.Stations.Ward.StationWardSpatial

/-! Physical tests on the original metric and scalar variation, before
any use of the master equations or division by a radial power. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2500000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}
  {u v : QuotientPoint → ℝ}

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

namespace StationRankCone

variable (C : StationRankCone D B θ u v H)

/-- Time derivatives on the support of the spacetime cutoff retain
one power of the radius. -/
def WardRadial (ψ : QuotientPoint → ℝ) (n m : ℕ) (A : ℝ) : Prop :=
  ∀ w : Label, Annular (amplitude c.hbar w) → ∀ i : ModeIndex,
    let Y := flightFrameWardRead C (faceWardVariation (C.P.realize hχ C.hz) w) i
    ∀ q ∈ tsupport ψ, 0 < q.2 →
      ContDiffAt ℝ ∞ (fun t => Y (t,q.2)) q.1 ∧
      ∀ j ≤ n, |iteratedDeriv j (fun t => Y (t,q.2)) q.1| ≤
        A * xNorm m (energyData c w) * q.2 / (1+(i.degree:ℝ))^n

/-- The high carrier test after clearing the pole of order P. Both
label prices here are at order 17, independently of J and d. -/
def WardCleared (T : ℝ) (ψ : QuotientPoint → ℝ) (W : FrameOp)
    (Q S A : ℝ) (l P J d : ℕ) (L : ℝ) : Prop :=
  ∀ (i : ModeIndex) (k : ℤ) (s : ℝ), S ≤ s →
    let n := 1+|(k:ℝ)|
    let q := 1+1+(i.degree:ℝ)+|(k:ℝ)|
    q ≤ (1+s^2)^(J+1) → (0 ≤ k ∨ n > Q*(1+s^2) ∨ Q*n < 1+s^2) →
    ∀ a : Space3, ‖a‖ = 1 → ∀ z : Amp, ∀ hz : Annular z, normAmp z = 1 →
      tsupport z ⊆ ball (s^2 • a) 10 →
      let y := amplitudePoint hz.1
      ∀ ε > (0:ℝ), ∃ η > (0:ℝ), ∀ w u : Label,
        Annular (amplitude c.hbar w) → Annular (amplitude c.hbar u) →
        ‖amplitudePoint (amplitude_valid c.quantum w) - W y‖ ≤ η →
        ‖amplitudePoint (amplitude_valid c.quantum u) - W (Complex.I • y)‖ ≤ η →
        xNorm 17 (energyData c w) ≤ L * (1+s^2)^18 →
        xNorm 17 (energyData c u) ≤ L * (1+s^2)^18 →
        let E := C.P.realize hχ C.hz
        let Z := flightFrameWardRead C (faceWardVariation E w) i
        let Y := flightFrameWardRead C (faceWardVariation E u) i
        ∀ᵐ r : ℝ ∂volume, r ∈ Ioo 0 b →
          r^P * ‖stationWaveTimeColumn T (fun t => ψ (t,r)) Z k r +
            Complex.I * stationWaveTimeColumn T (fun t => ψ (t,r)) Y k r‖ ≤
            q^l * (A*(s⁻¹)^d + ε)

end StationRankCone

end QG.Scalar.Measurements.Stations
