import QG.Scalar.Measurements.Stations.Writing.StationGrazingLimit
import QG.Scalar.Measurements.Stations.Writing.StationGrazingReturn
import QG.Scalar.Measurements.Stations.Recovery.StationBandSpaces
import QG.Scalar.Measurements.Stations.Optics.StationInversePrior
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingDatePairs

/-! Strong continuity of each powered grazing compression in the actual returned frame. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Approximation
open QG.Canonical.Stations QG.Canonical.StationSources QG.Canonical.StationFlags
open QG.Scalar.Fields
open QG.ScalarModel.Stations (Record)

set_option autoImplicit false

open QG.Scalar.Laboratory.NativePilotAdmission (pilotGrazing_poweredDates)
open QG.Scalar.Laboratory.PilotGrazingDatePairs (grazing_powered_coefficients_continuous)
open private grazingWindow_data grazingEndpoint_laws from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
open private stationReturnInverse_valid stationReturnInverse_pair
  from QG.Scalar.Measurements.Stations.Readout.StationReturnFrame
open private tangent_inverse_continuousOn from QG.Scalar.Geometry.Flow.StrongTransport

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
    {S : History → Tangent} {Φ : Geometry.EinsteinFlow c}

theorem stationGrazingMotion (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis) (hΦ : QG.Scalar.Integration.PilotBounds Φ e S) (hL : 0 < L)
    (T : PilotPlan w P N L C) (β : P.box) (i : Fin 6) (r : Record)
    {y p u date E} (hs : T.sites i r = .grazing y p u date E) (hp : pairedFlight S T i r) :
    let A := T.arms i r
    ∃ V : Bool → ℝ → Unitary x.H x.H,
      (∀ side s j (t : ℝ) v, w.W (t • axis (E side).frame j) (V side s v) =
        V side s (x.F.D (t • pilotBandAxes (S [(P.z β.val,s)]) (E side) (T.K i) j) v)) ∧
      ∀ side v, ContinuousOn
        (fun s => pullOp (V side s) (A.cut s * A.generator s * A.cut s) v)
        (bumpDates u (date side)) := by
  classical
  let R (s : ℝ) := S [(P.z β.val, s)]
  let g (side : Bool) (s : ℝ) := pilotBandAxes (R s) (E side) (T.K i)
  have hAxes (side : Bool) := ((grazingWindow_data T i r hs).1 side).2.2.2.2.1
  have hUndilate (f : Amp) : dilate L⁻¹ (dilate L f) = f := by
    simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) f
  have hq (side : Bool) (j : Fin (E side).n) : Amplitude ((E side).q (T.K i) j) := by
    have h := dilate_valid (inv_pos.mpr hL) ((E side).frame.skew.1 j).1
    rwa [(hAxes side j).1, hUndilate] at h
  have hpAxis (side : Bool) (j : Fin (E side).n) : Amplitude ((E side).p (T.K i) j) := by
    have h := dilate_valid (inv_pos.mpr hL) ((E side).frame.skew.1 j).2
    rwa [(hAxes side j).2, hUndilate] at h
  have hShift (side : Bool) (s : ℝ) :
      Shift (fun j => g side s (j,false)) (fun j => g side s (j,true)) := by
    change Shift (fun j => (R s).inverse ((E side).q (T.K i) j))
      (fun j => (R s).inverse ((E side).p (T.K i) j))
    refine ⟨fun j => ⟨stationReturnInverse_valid (R s) (hq side j),
      stationReturnInverse_valid (R s) (hpAxis side j)⟩, fun j k => ?_⟩
    rw [stationReturnInverse_pair (R s) (hq side j) (hq side k),
      stationReturnInverse_pair (R s) (hpAxis side j) (hpAxis side k),
      stationReturnInverse_pair (R s) (hq side j) (hpAxis side k)]
    simpa only [(hAxes side j).1, (hAxes side k).1, (hAxes side j).2, (hAxes side k).2,
      dilate_pair hL] using (E side).frame.skew.2 j k
  choose V hV using fun side s => stationGrazingReturn a F basis hx (E side).frame
    (g side s) (hShift side s)
  obtain ⟨B, hB, transport⟩ := stationPrior_transport hΦ
  have hCoeff := grazing_powered_coefficients_continuous i r hs hp (transport (T.predict i r)).2
  have hInverse {f : Amp} (hf : Amplitude f) :
      ContinuousOn (fun s => ampLp ((R s).inverse f)) (Icc 0 P.time) :=
    tangent_inverse_continuousOn hB (fun s hs => ((transport β).1 s hs).1) (transport β).2 hf
  refine ⟨V, hV, ?_⟩
  intro side v
  have hDates := (pilotGrazing_poweredDates hs).2 side
  have hAxis (j : AxisIndex (Fin (E side).n)) :
      ContinuousOn (fun s => ampLp (g side s j)) (bumpDates u (date side)) := by
    rcases j with ⟨j, slot⟩
    cases slot
    · exact (hInverse (hq side j)).mono (fun _ ht => Ioo_subset_Icc_self (hDates ht))
    · exact (hInverse (hpAxis side j)).mono (fun _ ht => Ioo_subset_Icc_self (hDates ht))
  have hValid (j : AxisIndex (Fin (E side).n)) (s : ℝ) : Amplitude (g side s j) := by
    rcases j with ⟨j, slot⟩
    cases slot
    · exact ((hShift side s).1 j).1
    · exact ((hShift side s).1 j).2
  obtain ⟨hCut, hEndpoint⟩ := grazingEndpoint_laws T i r hs side
  have hLinear (s : ℝ) (ht : s ∈ bumpDates u (date side)) :
      Canonical.PilotSettings.linearCut (E side).frame ((E side).coefficients s)
        (C * (T.arms i r).P) (E side).cut
        ((T.arms i r).cut s * (T.arms i r).generator s * (T.arms i r).cut s) := by
    rw [(hEndpoint s ht).1]
    exact (hEndpoint s ht).2
  intro s ht
  have hNearby : ∀ᶠ t in 𝓝[bumpDates u (date side)] s,
      t ∈ bumpDates u (date side) := self_mem_nhdsWithin
  exact stationGrazingLimit (hShift side s) (.of_forall (hShift side))
    (fun j => (ampLp_tendsto (hValid j) (hValid j s)).mp (hAxis j s ht))
    (hV side s) (.of_forall (hV side)) hCut (hLinear s ht)
    (hNearby.mono hLinear) (hCoeff side s ht) v

end QG.Scalar.Measurements.Stations
