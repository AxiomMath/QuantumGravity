import QG.Scalar.Measurements.Stations.Optics.StationOpticalSelection
import QG.Scalar.Measurements.Stations.Rays.StationCapCompare
import QG.Scalar.Fields.Flight.Optics.FlightConeTransport

/-! The outer box carries one physical Ward density and one canonical energy bound. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields
open QG.Scalar.Geometry (EinsteinFlow)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

open private prescribed_probe_box twice_tendsto from
  QG.Scalar.Measurements.Stations.Optics.StationOpticalSelection
open private box_transport from QG.Scalar.Fields.Flight.Optics.FlightConeTransport

private theorem stationWardFour : Tendsto (fun b : ℝ => 4*b) (𝓝[>] 0) (𝓝[>] 0) := by
  have hScale := twice_tendsto.comp twice_tendsto
  change Tendsto (fun b : ℝ => 2*(2*b)) (𝓝[>] 0) (𝓝[>] 0) at hScale
  simpa only [← mul_assoc, show (2:ℝ)*2 = 4 by norm_num] using hScale

/-- Select the prescribed outer box and the Ward density uniformly over its parameter ball. -/
theorem stationWardOuter {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {τ : ℝ} (hχ : Completion χ) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hSize : e.small ≤ G.size) (hRadius : e.radius ≤ G.base.radius)
    (ht : e.time ≤ G.time) {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen G e M)
    (hτ : 0 < τ) {cap : ℝ} (hcap : 0 < cap) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ D : StationLowDomain e χ τ a,
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      let p : Param := (Real.pi*c.G*η^2,a)
      ∃ B : SeedBox e hχ (4*b) τ p, B.r = r ∧ Nonempty (StationProbeBox B cap) ∧
      ∃ R : StationRankBox D B, ∃ K ≥ (1:ℝ),
      ∃ T : ∀ θ ∈ closedBall p B.r, Amp → FaceAffineL2 (B.D θ).B,
        (∀ θ hθ, FlightWardOn (B.D θ) hχ θ τ (T θ hθ)) ∧
        (∀ θ hθ, ∀ C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q))
          (T θ hθ), C.CanonicalBound K) := by
  filter_upwards [prescribed_probe_box hχ G hFlow hLift hSize hRadius ht hGreen hτ hcap,
    self_mem_nhdsWithin] with a hProbe ha
  intro D
  filter_upwards [stationWardFour.eventually hProbe,
    stationWardFour.eventually (D.canonical (hχ := hχ) (show 0 < a from ha)),
    self_mem_nhdsWithin] with b hb hCanonical hPos
  filter_upwards [hb, hCanonical] with η hη hCanonical
  filter_upwards [hη, hCanonical] with r hr hCanonical
  obtain ⟨B, hB, _, ⟨P⟩⟩ := hr
  have hRad : (4*b) ∈ Icc (4*b) (2*(4*b)) :=
    ⟨le_rfl, by linarith [show 0 < b from hPos]⟩
  obtain ⟨R, K, hK, hBound⟩ := hCanonical (4*b) hRad B hB
  obtain ⟨T, hT, _⟩ := box_transport P
  exact ⟨B, hB, ⟨P⟩, R, K, hK, T, hT, fun θ hθ C => hBound θ hθ C⟩

end QG.Scalar.Measurements.Stations
