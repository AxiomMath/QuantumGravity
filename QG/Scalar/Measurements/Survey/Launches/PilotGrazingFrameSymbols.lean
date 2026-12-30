import QG.Scalar.Measurements.Survey.Launches.PilotGrazingFrameTrial
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingLocalRows

/-! The physical input at the two signs of momentum and along a signed ray. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric MeasureTheory ScalarModel ScalarModel.Null Boson Fields QG.Scalar.Laboratory Canonical Canonical.Stations
open QG.Scalar.Laboratory.PilotGrazingAmbient (seedLabel)
open QG.Scalar.Geometry
open Barriers (modes)
open scoped Matrix InnerProductSpace SchwartzMap Topology

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Phase" => Space3 × Space3

/-- One scale threshold suffices for every entry, date and ray in
a family with a common quadratic bound. -/
theorem pilotGrazingCentralThreshold (C : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ z : ℂ, ‖z‖ ≤ C*(l⁻¹)^2 → PilotGrazingCentralEntry true l z := by
  filter_upwards [eventually_ge_atTop C,eventually_gt_atTop (0:ℝ)] with l hC hl
  intro z hz
  refine hz.trans ?_
  rw [pow_two,← mul_assoc]
  exact mul_le_of_le_one_left (inv_nonneg.mpr hl.le) (mul_inv_le_one_of_le₀ hC hl.le)

/-- Frame corrections and local symbol estimates. The order of the hierarchy
and the bounds on the lower matrix precede the envelope bounds. The reading
at a given date uses only the projected action and two ordered rows on the
uncorrected series. -/
def PilotGrazingFrameSymbols {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {B : SeedBox e hχ b τ center}
    (F : EinsteinFlow c) (J : SeedPilotAnnulus B) (ρ : ℝ) (small : Bool := false) : Prop :=
  ∃ L : ℕ, ∃ W ≥ (1:ℝ),
  ∀ D ≥ (0:ℝ), ∀ R ≥ (1:ℝ), ∀ E ≥ (1:ℝ), ∀ d₀ > (0:ℝ),
  ∀ T₀ : ℕ → ℝ, (∀ j, 0 ≤ T₀ j) → ∀ Δ₀ ∈ Ioc 0 J.T, ∃ Δ ∈ Ioc 0 Δ₀,
  ∃ r ≥ (16:ℕ), ∃ d > (0:ℝ), ∃ (order : ℕ → ℕ) (T : ℕ → ℝ), (∀ j, 0 ≤ T j) ∧
  ∀ S : ℕ × ℕ → ℝ, (∀ j, 0 ≤ S j) →
    PilotGrazingFrozenTest F J ρ (2*r) S ∧
    ∃ k : ℕ, ∃ d' > (0:ℝ), ∃ (order' : ℕ → ℕ) (T' : ℕ → ℝ), (∀ j, 0 ≤ T' j) ∧
    ∃ M ≥ (1:ℝ), ∀ᶠ l : ℝ in atTop, ∀ θ ∈ closedBall center B.r,
    ∀ Y : ℝ → FrameOp, (∀ t, |t| < τ/2 → FlightFrameLogAt B θ t D (Y t)) →
    ∀ (y p : ℝ → Space3) (A : ℝ → Phase → ℂ),
      ScalarModel.Stations.ray (B.D θ).g (-Δ) Δ y p →
      (∀ t ∈ Icc (-Δ) Δ, ‖y t‖ ∈ Ioo (J.lo/2) (2*J.hi) ∧ ‖p t‖ ∈ Ioo (1/4:ℝ) 4 ∧
        ∀ v ∈ ball (0:Phase) d₀, A t v =
          (ScalarModel.Stations.coneFrequency (B.D θ).g t (y t+v.1) (p t+v.2) : ℂ)) →
    ∃ a : List (ℝ → Factor), a.length ≤ L ∧
      (∀ t, |t| < τ/2 → ∀ g ∈ a, FlightFrameShift b W (g t) ∧
        DifferentiableAt ℝ (fun s => (g s).1) t ∧ DifferentiableAt ℝ (fun s => (g s).2) t ∧
        ‖deriv (fun s => (g s).1) t‖ ≤ W ∧ ‖deriv (fun s => (g s).2) t‖ ≤ W) ∧
      let list := fun t => a.map (fun g => g t)
      let P := fun t => flightFrameInverse (Y t) (list t)
      (∀ g ∈ list 0, ∀ (O : Space3 ≃ₗᵢ[ℝ] Space3) (u v : amplitudeSpace),
        frameRep v.val =ᵐ[volume] facePastRotateAmp O (frameRep u.val) →
        frameRep (g.1 v).val =ᵐ[volume] facePastRotateAmp O (frameRep (g.1 u).val)) ∧
      ∃ G : ℝ → Component → Component → Phase → ℂ,
        (∀ i j n, ContinuousOn (fun t => iteratedFDeriv ℝ n (G t i j) 0) (Icc (-Δ) Δ)) ∧
        (∀ t ∈ Icc (-Δ) Δ, ∀ i j, PilotGrazingSymbolBounds l d (2*r) 0 order T (G t i j)) ∧
        (∀ t ∈ Icc (-Δ) Δ, ∀ i, i ≠ sc → PilotGrazingCentralEntry small l (G t sc i 0)) ∧
      ∀ t ∈ Icc 0 (Δ/2), ‖y t‖ ∈ Ioo J.lo J.hi → 1/2 ≤ ‖p t‖ → ‖p t‖ ≤ 2 →
        PilotGrazingSymbolBounds l d (2*r) 2 order (T₀+T) (A t) →
        PilotGrazingLocalRows (2*r) S l d' M k order' T' (y t) (p t) (list t) ∧
        (DifferentiableAt ℝ P t → ‖P t‖ ≤ E → ‖deriv P t‖ ≤ E →
        ∀ U : Tangent, FlightFrameAt b R (Y t) (list t) U →
        ∀ m w, FlightFrameSymbol (2*r) S l (y t) (p t) (A t) (G t) m w →
        ∀ h ∈ ({1,Complex.I} : Set ℂ),
          normAmp (flightFrameVelocity c l (P t) (deriv P t) h m w -
            vectorField (F.gradient.linearization (F.flow (energyData c (seedLabel c χ θ)) t)
              (flightFrameSeed c U l (h • frameRep m.val)))) ≤ M*(l⁻¹)^8)

/-- The same physical estimates with off-diagonal central scalar entries
bounded by the inverse scale on the full signed interval. -/
abbrev PilotGrazingSmallFrameSymbols {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {B : SeedBox e hχ b τ center}
    (F : EinsteinFlow c) (J : SeedPilotAnnulus B) (ρ : ℝ) : Prop :=
  PilotGrazingFrameSymbols F J ρ true

end QG.Scalar.Measurements.Stations
