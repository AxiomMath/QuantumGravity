import QG.Scalar.Measurements.Stations.Ward.StationWardAverage
import QG.Scalar.Measurements.Stations.Ward.StationWardLabelPrice
import QG.Scalar.Measurements.Stations.Ward.StationWardScale

/-! The spatial estimate is needed only at large incident momentum
and polynomially bounded time frequency and degree. -/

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

/-- At derivative order J the ordinary high-index estimate covers
q above (1+s²)^(J+1). Allow polynomial losses of order l in the remaining
spatial estimate. The physical energy bound here can be of lower order j. -/
def StationRankCone.WardSpatial (C : StationRankCone D B θ u v H)
    (T : ℝ) (ψ : QuotientPoint → ℝ) (W : FrameOp) (Q S A : ℝ)
    (l j J d : ℕ) (L : ℝ) : Prop :=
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
        xNorm j (energyData c w) ≤ L * (1+s^2)^(j+1) →
        xNorm j (energyData c u) ≤ L * (1+s^2)^(j+1) →
        ∀ Z Y, C.MasterRead (amplitude c.hbar w) Z → C.MasterRead (amplitude c.hbar u) Y →
        ∀ᵐ r : ℝ ∂volume, r ∈ Ioo 0 b →
          ‖stationWaveTimeColumn T (fun t => ψ (t,r)) (Z i) k r +
            Complex.I * stationWaveTimeColumn T (fun t => ψ (t,r)) (Y i) k r‖ ≤
            q^l * (A*(s⁻¹)^d + ε)

end QG.Scalar.Measurements.Stations
