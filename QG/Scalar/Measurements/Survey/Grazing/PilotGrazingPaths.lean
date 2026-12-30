import QG.Scalar.Fields.Flight.Grazing.FlightGrazingPhysical
import QG.Scalar.Measurements.Survey.Rim.PilotChosenSchedule
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingForcedPath
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingLocalized
import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayChart

/-! Physical inputs on the short interval before the choice of reciprocal bases. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Metric Set MeasureTheory ScalarModel ScalarModel.Null ScalarModel.Shares Boson Canonical
open Canonical.Stations Canonical.PilotSettings Canonical.StationSources
open QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient Fields
open Barriers (modes)
open ScalarModel.Stations (frequency levels faceSlopes)
open scoped Classical InnerProductSpace Interval SchwartzMap Topology

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {B : SeedBox e hχ b τ center}

/-- Initial and residual bounds, localization and the signed comparison
on a single ray. The amplitude budget is available before saturation,
and both errors are requested only after the short time is fixed. -/
def PilotGrazingPaths (F : Geometry.EinsteinFlow c) (J : SeedPilotAnnulus B) (ρ : ℝ) : Prop :=
  let seed := fun θ => energyData c (seedLabel c χ θ)
  ∃ floor : ℝ, ∀ κ : Fin 6 → ℝ, (∀ i, floor < κ i ∧ 1 ≤ κ i) →
    ∃ R ≥ (1:ℝ), ∃ Δ ∈ Ioc 0 τ, ∀ᶠ t₀ in 𝓝[>] (0:ℝ), t₀ < Δ/2 → t₀ ≤ J.T →
    ∃ A ≥ (1:ℝ), ∀ ε > (0:ℝ), ∀ ξ > (0:ℝ),
    ∃ q : ℕ, ∃ U : Set 𝓢(Space3, ℂ), IsCompact U ∧
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val →
    ∀ θ ∈ closedBall center B.r, ∀ (y p : ℝ → Space3),
      ScalarModel.Stations.ray (B.D θ).g 0 t₀ y p →
      b - ‖y 0‖ = 1/N → ‖p 0‖ = 1 → 1 - (⟪y 0,p 0⟫_ℝ/‖y 0‖)^2 = 1/N →
      (∀ t ∈ Icc 0 t₀, ‖y t‖ ∈ Ioo J.lo J.hi ∧ 1/2 ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2 ∧
        1/(2*N) ≤ (B.F θ).radius t - ‖y t‖ ∧
        (B.F θ).radius t - ‖y t‖ ≤ 2/N ∧ ⟪y t,p t⟫_ℝ < 0) →
      let K := κ i * frequency N i
      ∃ (f : Amp) (v force : ℝ → Amp),
        PilotGrazingForcedPath F (seed θ) N b t₀ R A f v force ∧
        (∀ t ∈ Ioo 0 t₀, PilotGrazingLocalized c q U N K (y t) (p t) (v t)) ∧
        ∀ t ∈ Icc (pilotChosenGrazingStart t₀ i) (pilotChosenGrazingStop t₀ i),
          FlightGrazingTrial F B Δ A ρ ε ξ θ t (y t) (p t) K f

end QG.Scalar.Measurements.Stations
