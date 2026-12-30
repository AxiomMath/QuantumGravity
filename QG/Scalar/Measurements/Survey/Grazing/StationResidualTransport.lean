import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingResiduals
import QG.Scalar.Measurements.Stations.StationCanonicalTransport

/-! The physical estimates on the full parameter ball of the grazing test. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric ScalarModel ScalarModel.Null ScalarModel.Shares Canonical.Null Canonical.Stations
open Boson Fields QG.Scalar.Geometry QG.Scalar.Laboratory
open Barriers (modes)
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {F : EinsteinFlow c} {τ : ℝ}

open private eventually_seed_small from QG.Scalar.Measurements.Stations.Variation.SourceKernel

/-- The whole parameter ball used in the frozen comparison has small
energy. Its distance to the vacuum line bounds its radius. -/
theorem stationGrazing_small (e : Canonical.Background x) (χ : Test)
    (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), let p : Param := (Real.pi*c.G*η^2,a)
      ∀ {r ρ : ℝ}, 0 ≤ r → 0 ≤ ρ →
      cthickening ρ (closedBall p r) ⊆ {θ : Param | 0 < θ.1} →
      ∀ β ∈ cthickening ρ (closedBall p r),
        xNorm 6 (energyData c (QG.Scalar.Laboratory.PilotGrazingAmbient.seedLabel c χ β)) < δ := by
  obtain ⟨d,hd,small⟩ := Metric.eventually_nhds_iff.mp (eventually_seed_small e χ a hδ)
  have tends : Tendsto (fun η : ℝ => Real.pi*c.G*η^2) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun η : ℝ => Real.pi*c.G*η^2) := by fun_prop
    simpa [ContinuousWithinAt] using (h.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
  filter_upwards [tends.eventually (Iio_mem_nhds (half_pos hd))] with η hη
  intro p r ρ hr hρ thick β hβ
  rw [cthickening_closedBall hρ hr] at thick hβ
  have hFar : ρ+r < dist (0,a) p := by
    by_contra! h
    exact (lt_irrefl (0:ℝ)) (thick (mem_closedBall.mpr h))
  have hNear : dist p (0,a) < d/2 := by
    have hu := mul_nonneg (mul_pos Real.pi_pos c.gravity).le (sq_nonneg η)
    simpa only [p,Prod.dist_eq,Real.dist_eq,sub_zero,sub_self,abs_zero,abs_of_nonneg hu,
      max_eq_left hu] using
      (show Real.pi*c.G*η^2 < d/2 from hη)
  apply small
  rw [dist_comm] at hFar
  exact (dist_triangle β p (0,a)).trans_lt
    ((add_lt_add ((mem_closedBall.mp hβ).trans_lt (hFar.trans hNear)) hNear).trans_eq (add_halves d))

/-- The two energy transports, the corrected wave tests and the signed
residuals suffice on one registered field. In the third input the cap
also holds on the full neighbourhood of the forecast. -/
theorem stationPilot_of_residuals (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S) (hS : Canonical.Linearizes e S)
    (hτ : 0 < τ) (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    (hFlow : e.flow = F.flow) (htime : e.time ≤ F.time)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)
    (fitted : ∀ (χ : Test) (hχ : Completion χ), ∃ U : Optical.Annulus e hχ τ,
      StationFittedChoices w U hF hS hτ)
    (physical : ∀ (χ : Test) (hχ : Completion χ), ∃ δ > (0:ℝ),
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
    let p : Param := (Real.pi*c.G*η^2,a)
    ∀ (B : SeedBox e hχ b τ p), B.r = r →
    ∀ {cap ε : ℝ} {O Q} (A : StationOpticalPair B (2*b) ε cap O Q), cap ≤ δ →
    ∀ {y : ℝ} {I : Band}, StationCellPatch b y B.r I →
    ∀ (R : ∀ θ ∈ closedBall p B.r, Amp → FaceAffineL2 (B.D θ).B)
      (R₁ : ∀ θ ∈ closedBall p A.large.r, Amp → FaceAffineL2 (A.large.D θ).B),
    (∀ θ hθ, FlightWardOn (B.D θ) hχ θ τ (R θ hθ)) →
    (∀ θ hθ, FlightWardOn (A.large.D θ) hχ θ τ (R₁ θ hθ)) →
    ∃ M ≥ (1:ℝ), ∃ N ≥ (1:ℝ),
      (∀ θ hθ, FlightConeEnergy c I M (B.D θ).regular.2.2.2.2.2.2.1 (R θ hθ)) ∧
      (∀ θ hθ, FlightConeEnergy c I N (A.large.D θ).regular.2.2.2.2.2.2.1 (R₁ θ hθ)) ∧
      ∀ {C : ℝ} (V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C)
        (V₁ : ∀ θ ∈ closedBall p A.large.r, Inverse modes (A.large.D θ) true C),
      (∀ θ hθ, StationWaveReading (V θ hθ) (stationProbeFace (B.D θ))) →
      (∀ θ hθ, StationWaveReading (V₁ θ hθ) (stationProbeFace (A.large.D θ))) →
      StationWindowPropagation B Q ∧
      ∀ ρ > (0:ℝ), cthickening ρ (closedBall p B.r) ⊆ B.V ∩ {θ : Param | 0 < θ.1} →
        (∀ β ∈ cthickening ρ (closedBall p B.r),
          xNorm 6 (energyData c (QG.Scalar.Laboratory.PilotGrazingAmbient.seedLabel c χ β)) < δ) →
        ∀ J : SeedPilotAnnulus B, PilotGrazingResiduals F J ρ) :
    Canonical.Pilot w e S := by
  apply stationPilot_of_transport w hF hS hτ hLift hRadius hFlow htime sh sectors basis hx fitted
  obtain ⟨d,hd,paths⟩ := pilotGrazingPaths_of_residuals F hτ
  intro χ hχ
  obtain ⟨δ,hδ,tests⟩ := physical χ hχ
  refine ⟨min δ (min d (min e.small (e.time/τ))),
    lt_min hδ (lt_min hd (lt_min e.positive.2.1 (div_pos e.positive.2.2.1 hτ))),?_⟩
  filter_upwards [tests] with a allB
  filter_upwards [allB] with b allη
  filter_upwards [allη, stationGrazing_small e χ a hδ] with η allR thick
  filter_upwards [allR] with r atRadius
  intro p B hB cap ε O Q A hCap y I patch R R₁ hR hR₁
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hCap
  obtain ⟨M,hM,N,hN,inner,outer,flight⟩ := atRadius B hB A h₁ patch R R₁ hR hR₁
  refine ⟨M,hM,N,hN,inner,outer,?_⟩
  intro C V V₁ read read₁
  obtain ⟨waves,launch⟩ := flight V V₁ read read₁
  refine ⟨waves,?_⟩
  intro ρ hρ hThick J
  obtain ⟨hSize,hTime⟩ := le_min_iff.mp h₂
  obtain ⟨_,_,transport⟩ := A.small.angularTransport hF hS hτ hTime V I patch.top
  exact paths hF B (fun θ hθ => (A.small.size θ hθ).trans_le hSize) V patch.top transport J
    (launch ρ hρ hThick (thick B.positive.1.le hρ.le (fun _ h => (hThick h).2)) J)

end QG.Scalar.Measurements.Stations
