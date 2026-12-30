import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingCenterDerivative
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingRates

/-! Uniform grazing rate and velocity bounds on a common ball. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.DifferenceProof QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.PilotGrazingFlightInsertions
open private gradient_rate_bounds_on from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingRates
open private gradientRate_sub_ae from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingCenterDerivative

set_option autoImplicit false

theorem flight_grazing_rates {c : Constants} (F : EinsteinFlow c) :
    ∃ r > (0:ℝ), ∀ M ≥ (0:ℝ), ∃ B ≥ (0:ℝ), ∃ D ≥ (0:ℝ),
    ∀ {y a : Amp}, SmoothEnergy y → xNorm 6 y ≤ r → SmoothEnergy a → xNorm 3 a ≤ M →
    ∀ {u v : Amp}, SmoothEnergy u → SmoothEnergy v →
      normAmp (gradientRate F y a u - gradientRate F y a v) ≤ B * normAmp (u-v) ∧
      normAmp (vectorField (gradientRate F y a u)) ≤ D * xNorm 1 u := by
  obtain ⟨ρ, hρ, hρG, hUniform⟩ := F.gradient.jet_uniform
  obtain ⟨A, hA, hJet⟩ := hUniform 3
  have hHalf : ρ / 2 < ρ := by linarith
  refine ⟨ρ / 2, by positivity, ?_⟩
  intro M hM
  have hCap : 0 ≤ max (ρ / 2) M := hM.trans (le_max_right _ _)
  obtain ⟨B, hB, D, hD, hRate⟩ := gradient_rate_bounds_on F hρG hA.le hCap hJet
  refine ⟨B, hB, D, hD, ?_⟩
  intro y a hy hy6 ha ha3 u v hu hv
  have hyρ : inBall ρ y :=
    ⟨hy 2, ((lower_X (by decide : 2 ≤ 6) (hy 6)).2.trans hy6).trans_lt hHalf⟩
  have hyG : inBall F.gradient.radius y := ⟨hyρ.1, hyρ.2.trans_le hρG⟩
  have hyCap : xNorm 4 y ≤ max (ρ / 2) M :=
    (lower_X (by decide : 4 ≤ 6) (hy 6)).2.trans (hy6.trans (le_max_left _ _))
  have haCap : xNorm 3 a ≤ max (ρ / 2) M := ha3.trans (le_max_right _ _)
  have rate {w : Amp} (hw : SmoothEnergy w) :=
    hRate hyρ hy hyCap ha haCap ha haCap ha haCap hw
  refine ⟨?_, (rate hu).2.2.2.2.2⟩
  rw [← normCongr (gradientRate_sub_ae F hyG (hu 2) (hv 2))]
  exact (rate (fun m => x_sub (hu m) (hv m))).2.2.1

end QG.Scalar.Fields
