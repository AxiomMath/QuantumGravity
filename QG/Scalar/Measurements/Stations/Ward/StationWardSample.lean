import QG.Scalar.Measurements.Stations.Ward.StationWardCombined
import QG.Scalar.Measurements.Stations.Ward.StationWardPackets

/-! Signed time averages on individual incident packets. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2500000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}
  {u v : QuotientPoint → ℝ}

/-- One pair of approximations for the excluded signs of the given time
frequency. The amplitude norm used to approximate the inverse images is
chosen after the frequency and can be arbitrarily strong. -/
def StationRankCone.WardSample (C : StationRankCone D B θ u v H) (T : ℝ)
    (ψ : QuotientPoint → ℝ) (F : Tangent) (R A : ℝ) (N : ℕ) : Prop :=
  ∀ (i : ModeIndex × ℤ) (s : ℝ), 2 ≤ s →
    let n := 1+|(i.2:ℝ)|
    let q := 1+1+(i.1.degree:ℝ)+|(i.2:ℝ)|
    ∀ p : Space3, ‖p‖ = 1 → ∀ z : Amp, Annular z → normAmp z = 1 →
      tsupport z ⊆ ball (s^2 • p) 10 →
      ∀ j : ℕ, ∀ ε > (0:ℝ), ∃ f g : Amp, Annular f ∧ Annular g ∧
        xNorm j (f - F.inverse z) ≤ ε ∧ xNorm j (g - F.inverse (Complex.I • z)) ≤ ε ∧
        ∃ Z W, C.MasterRead f Z ∧ C.MasterRead g W ∧
          ∀ k ∈ ({i.2,-i.2} : Set ℤ), (0 ≤ k ∨ n > R*(1+s^2) ∨ R*n < 1+s^2) →
            ∀ᵐ r : ℝ ∂volume, r ∈ Ioo 0 b →
              ‖stationWaveTimeColumn T (fun t => ψ (t,r)) (Z i.1) k r +
                Complex.I * stationWaveTimeColumn T (fun t => ψ (t,r)) (W i.1) k r‖ ≤
                A/(q+s^2)^N + ε

end QG.Scalar.Measurements.Stations
