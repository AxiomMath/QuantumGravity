import QG.Scalar.Fields.Flight.Time.FlightFrameTimeSpatialBound
import QG.Scalar.Fields.Flight.Grazing.FlightFrameSlots
import QG.Scalar.Measurements.Stations.Waves.StationWaveSharpTemporal
import QG.Scalar.Measurements.Stations.StationMeasuredTime

/-! Time localization on the two installed physical readings of
the registered Einstein development. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null ScalarModel.Shares Canonical.Null Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations QG.Scalar.Laboratory
open private stationWaveRealCutoff from QG.Scalar.Measurements.Stations.Waves.StationWaveCover

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

attribute [local instance] flightFrameTopology

/-- The two readings at b and 2b have a common time cutoff and
the required temporal estimate for every compact set of dates. -/
theorem flight_frame_time_estimates {c : Constants} {x : Realized c}
    {e : Canonical.Background x} (F : EinsteinFlow c) {τ : ℝ} (hτ : 0 < τ)
    (hFlow : e.flow = F.flow) (hLift : e.lift = F.base.lift)
    (hRadius : e.radius ≤ F.base.radius) : StationTimeEstimates e τ := by
  obtain ⟨U,V,hU,hV,hVU⟩ := flight_frame_slots
  obtain ⟨d,hd,moment⟩ := flight_frame_time_spatial F hτ hFlow hLift hRadius hU hV hVU
  intro χ hχ
  obtain ⟨q,hq,screen⟩ := flight_frame_time_screen F hτ hFlow hLift hRadius hU hV hVU hχ
  refine ⟨min d q,lt_min hd hq,?_⟩
  filter_upwards [screen] with a ha
  filter_upwards [ha] with b hb
  filter_upwards [hb] with η hη
  filter_upwards [hη] with r hr
  intro y B hB cap ε O Q A hcap _ _ _ _ W W₁ hW hW₁ J hJ hb
  obtain ⟨t,ht,hmax⟩ := (hJ.insert (0:ℝ)).exists_isMaxOn
    ⟨0,mem_insert _ _⟩ continuousOn_id
  have ht₀ : 0 ≤ t := hmax (mem_insert _ _)
  have htb : t < b := by
    rcases ht with rfl|ht
    · exact B.spans.1
    exact (hb ht).2
  obtain ⟨l,htl,hlb⟩ := exists_between htb
  have hl : l ∈ Ioo 0 b := ⟨ht₀.trans_lt htl,hlb⟩
  have hJl : J ⊆ Ioo 0 l := fun s hs =>
    ⟨(hb hs).1,lt_of_le_of_lt (hmax (mem_insert_of_mem _ hs)) htl⟩
  obtain ⟨ψ,hψ⟩ := stationWaveRealCutoff hJ isOpen_Ioo hJl
  have hl' : l ∈ Ioc 0 b := ⟨hl.1,hl.2.le⟩
  obtain ⟨j,sharp⟩ := flight_frame_time_sharp A F hτ hLift hRadius hl' hψ.1 hψ.2.2.1
  obtain ⟨m,tests⟩ := moment A (hcap.trans (min_le_left ..)) hl' hψ.1 hψ.2.2.1 j
  obtain ⟨I,p,n,g,G,h⟩ := hr B hB A (hcap.trans (min_le_right ..)) m
  obtain ⟨M,hM,δ,hδ,H,scores⟩ := sharp h (tests h)
  obtain ⟨_,_,_,_,_,_,_,⟨D,_,K,_,slices⟩,_⟩ := h
  refine ⟨l,hl,?_⟩
  apply A.sharpTemporal W W₁ hW hW₁ F hLift hRadius hJ hl hψ
    (d := 2*b-l) (by linarith only [hl.2]) (by linarith) (N := n) (K := K) (H := H) hM hδ
  intro θ hθ
  obtain ⟨slice,length,bounds⟩ := slices θ hθ
  refine ⟨D,_,_,slice,length,bounds,?_⟩
  intro k s hs a ha hk hR z hz hn supp v y
  filter_upwards [scores θ hθ k s hs a ha hk hR z hz hn supp] with t ht
  exact fun ht' => ht ⟨ht'.1,ht'.2.trans_le (sub_le_self _ hl.1.le)⟩

end QG.Scalar.Fields
