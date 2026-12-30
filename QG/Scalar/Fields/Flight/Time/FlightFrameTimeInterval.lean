import QG.Scalar.Fields.Flight.Time.FlightFrameTimeRays
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeVacuum
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeOrigin
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeShort
import QG.Scalar.Measurements.Stations.Optics.StationOpticalData

/-! One short ray interval for the outer optical rectangle. The choice is
made before the box, with the strength and prior shrunk in the station
order. Both endpoints and the spatial centre are included. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology ContDiff Matrix InnerProductSpace SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Measurements.Stations
open Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Geometry QG.Geometry.Hamiltonian

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false


open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm

theorem flight_frame_time_interval {c : Constants} {x : Realized c}
    {e : Canonical.Background x} (F : EinsteinFlow c) {τ : ℝ} (hτ : 0 < τ)
    (hFlow : e.flow = F.flow) (hLift : e.lift = F.base.lift)
    {χ : Test} (hχ : Completion χ) :
    ∃ T ∈ Ioo (0:ℝ) (τ/4), ∃ R ≥ (1:ℝ),
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ b in 𝓝[>] (0:ℝ),
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      let p : Param := (Real.pi * c.G * η^2,a)
      ∀ (B : SeedBox e hχ b τ p), B.r = r →
      ∀ {ε cap : ℝ} {O Q}, StationOpticalPair B (2*b) ε cap O Q →
      ∀ θ ∈ closedBall p B.r, FlightFrameTimeRays F χ θ T R ∧
        ∀ s ∈ Icc 0 b, ∀ x ∈ Icc 0 (2*b),
          |(Q (θ,s,x)).1| < T ∧ |(Q (θ,s,x)).2| ≤ 1 := by
  obtain ⟨T,hT,R,hR,rays⟩ := flight_frame_time_rays F χ
    (show 0 < τ/4 by positivity)
  obtain ⟨d,hd,speed⟩ := flight_frame_time_vacuum F χ hFlow hLift
  refine ⟨T,hT,R,hR,?_⟩
  filter_upwards [flight_frame_time_origin c (lt_min (lt_min hT.1 hd) zero_lt_one)]
    with a ha
  filter_upwards [ha] with b hb
  filter_upwards [hb] with η hη
  filter_upwards [hη] with r hr
  intro p B hB ε cap O Q A θ hθ
  obtain ⟨hb,small,near⟩ := hr
  obtain ⟨hθ₀,hθ₁⟩ := near θ (hB ▸ hθ)
  obtain ⟨h₀,h₁⟩ := lt_min_iff.mp small
  obtain ⟨hT',hd'⟩ := lt_min_iff.mp h₀
  have hα : ‖rimStrengthToAmplitude c θ‖ < T :=
    hθ₁.trans_le ((min_le_left ..).trans (min_le_left ..))
  have hβ : ‖θ‖ < d := hθ₀.trans_le ((min_le_left ..).trans (min_le_right ..))
  refine ⟨rays _ hα.le,?_⟩
  obtain ⟨S⟩ := A.patch.slice θ (A.covers hθ)
  have he : 2*(2*b) < ε := A.lengths.2
  have hs := flight_frame_time_short S he (by
    intro t ht x hx
    refine speed θ hβ t x ?_ ?_
    · rw [abs_of_nonneg ht.1]
      linarith only [ht.2,hb,hd']
    · rw [abs_of_nonneg hx.1]
      linarith only [hx.2,hb,hd'])
  intro s hs' x hx
  obtain ⟨ht,hr'⟩ := hs s ⟨hs'.1,by linarith only [hs'.2,hb]⟩ x hx
  rw [abs_of_nonneg ht.1,abs_of_nonneg hr'.1]
  exact ⟨by linarith only [ht.2,hb,hT'],by linarith only [hr'.2,hb,h₁]⟩

end QG.Scalar.Fields
