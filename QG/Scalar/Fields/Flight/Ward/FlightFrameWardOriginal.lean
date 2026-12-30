import QG.Scalar.Fields.Flight.Ward.FlightFrameWardExpanded
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardCleared
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardRadialEstimate
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardClearedEstimate
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardScreens
import QG.Scalar.Measurements.Stations.Ward.StationWardOriginalEstimates

/-! The two original-field estimates on the outer Ward cone.
All modes share one cutoff, one set of cones and one cleared
expression on the same physical labels. -/

noncomputable section

open Filter Set MeasureTheory Metric
open scoped ContDiff Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false


open private ward_probes_transfer from QG.Scalar.Fields.Flight.Ward.FlightFrameWardScreens

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {τ : ℝ}

theorem flight_frame_ward_original (F : EinsteinFlow c)
    (hFlow : e.flow = F.flow) (hLift : e.lift = F.base.lift)
    (hRadius : e.radius ≤ F.base.radius) (hτ : 0 < τ) :
    StationWardOriginalEstimates F e τ := by
  intro χ hχ V hV
  obtain ⟨U,V',hU,hV',hVU⟩ := flight_frame_slots
  have hId (u) : V (U u) = u := by
    refine Eq.trans (b := V' (U u)) (Subtype.ext (frameRep_ext ?_)) (hVU u)
    filter_upwards [hV (U u),hV' (U u)] with k hk hk'
    exact hk.trans hk'.symm
  obtain ⟨δ,hδ,probe⟩ := flight_frame_ward_probes F hτ hFlow hLift hRadius hU hV hId
  refine ⟨δ,hδ,?_⟩
  intro cap hcap
  filter_upwards [self_mem_nhdsWithin] with a ha
  intro D
  filter_upwards [flight_frame_ward_expanded (hχ := hχ) D ha F.base hLift hRadius] with b hb
  filter_upwards [hb] with η hη
  filter_upwards [hη] with ρ hρ
  intro p B hB _ Y size same pair R H hH
  obtain ⟨s,t,r,z,T,h,strip,stop,hT,hTh,hh,hSum,ψ,cut,one⟩ :=
    flight_frame_ward_window B.spans.1
  let C := fun θ hθ => Classical.choice (R.member θ hθ (H θ hθ) (hH θ hθ))
  have sub (q) (hq : q ∈ Icc (0:ℝ) T ×ˢ Icc (0:ℝ) h) :
      0 ≤ q.1 ∧ q.1+q.2 ≤ b ∧ 0 ≤ q.2 :=
    ⟨hq.1.1,(add_le_add hq.1.2 hq.2.2).trans hSum.le,hq.2.1⟩
  obtain ⟨P,G,hG,he⟩ := (hρ B hB R sub C).clear
  have hTb := (hTh.trans hh).le
  have radial := flight_frame_ward_radial_estimate hTb cut C sub hG he
  obtain ⟨l,cols⟩ := flight_frame_ward_cleared_estimate hT hh cut C sub hG he
  refine ⟨s,t,r,z,T,h,strip,stop,hTh,hh,ψ,cut,one,C,radial,l,P,?_⟩
  intro J _ d
  obtain ⟨m,tests⟩ := probe pair hcap.2 ⟨hT,hTb⟩ d
  refine ⟨m,?_⟩
  intro I p₀ n g G₀ screen W echo
  exact cols J d (fun θ => W θ 0) (ward_probes_transfer size same (tests screen echo))

theorem flight_frame_ward_averages (F : EinsteinFlow c)
    (hFlow : e.flow = F.flow) (hLift : e.lift = F.base.lift)
    (hSize : e.small ≤ F.size) (hRadius : e.radius ≤ F.base.radius)
    (ht : e.time ≤ F.time) {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen F e M)
    (hτ : 0 < τ) : StationWardAverageEstimates e τ :=
  (flight_frame_ward_original F hFlow hLift hRadius hτ).averages
    hFlow hLift hSize hRadius ht hGreen hτ

end QG.Scalar.Fields
