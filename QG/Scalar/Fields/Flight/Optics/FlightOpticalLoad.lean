import QG.Scalar.Fields.Flight.Optics.FlightChartIdentity
import QG.Scalar.Fields.Flight.Optics.FlightChartOpen
import QG.Scalar.Fields.Flight.Optics.FlightCurlGerm
import QG.Scalar.Measurements.Stations.Optics.StationOpticalWaves

/-! The windowed Ward reading is independent of the auxiliary Bondi chart.
Only the germ inside the optical cone meets the active switch. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {χ : Test} {θ : Param} {τ d t ε : ℝ}
    {F : QuotientPoint → QuotientPoint}

theorem flight_optical_load (A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    {hχ : Completion χ} {W W' : Label → ModeIndex → QuotientPoint → ℝ}
    {u v u' v' : QuotientPoint → ℝ} (ht : t < 0) (hd : d < ε)
    (h : StationOpticalWard e hχ θ z τ d t F u v W)
    (h' : StationOpticalWard e hχ θ z τ d t F u' v' W')
    {l : ℝ} {g : QuotientPoint → ℝ} (hg : StationWaveWindow 0 l d g)
    (w : Label) {m : ModeIndex} (hm : m.type = .odd) :
    stationWaveLoad g (W w m) = stationWaveLoad g (W' w m) := by
  obtain ⟨P,hz,Q,hQ,hR⟩ := h
  obtain ⟨P',hz',Q',hQ',hR'⟩ := h'
  have hId := flight_chart_identity A hχ hz ht hd hQ
    (fun p a b c => (hR p a b c).1)
  have hId' := flight_chart_identity A hχ hz' ht hd hQ'
    (fun p a b c => (hR' p a b c).1)
  funext p
  by_cases hr : 0 < p.2
  · by_cases hp : p ∈ tsupport g
    · obtain ⟨h₀,_,h₁⟩ := hg.support p hp
      have ht' := ht.le.trans h₀.le
      have hEq := (hId p h₀.le h₁.le hr).trans (hId' p h₀.le h₁.le hr).symm
      have hSquare : p ∈ stationOpticalSquare ε :=
        ⟨⟨(neg_lt_zero.mpr A.width).trans h₀,by linarith only [hd,h₁,hr]⟩,
          (neg_lt_zero.mpr A.width).trans hr,by linarith only [hd,h₁,h₀]⟩
      have hNear : ∀ᶠ a : QuotientPoint in 𝓝 p,
          0 < a.1 ∧ a.1 + a.2 < d ∧ 0 < a.2 :=
        ((isOpen_lt continuous_const continuous_fst).inter
          ((isOpen_lt (continuous_fst.add continuous_snd) continuous_const).inter
            (isOpen_lt continuous_const continuous_snd))).eventually_mem ⟨h₀,h₁,hr⟩
      obtain ⟨hSmooth,hPatch,hPos,_⟩ := hQ.interior p ht' h₁.le hr
      obtain ⟨_,hPatch',hPos',_⟩ := hQ'.interior p ht' h₁.le hr
      have hOpen := flight_chart_open A hSquare hSmooth
        ((P.smooth.contDiffAt ((P.open_u.prod P.open_s).mem_nhds hPatch)).differentiableAt
          (by simp))
        (hNear.mono fun a ha => (hR a (ht.le.trans ha.1.le) ha.2.1.le ha.2.2).1)
      have hGerm : P.q =ᶠ[𝓝 (Q p)] P'.q := by
        rw [← hOpen]
        apply Filter.eventually_map.mpr
        filter_upwards [hNear] with a ha
        obtain ⟨h₀',h₁',hr'⟩ := ha
        have hEq' := (hId a h₀'.le h₁'.le hr').trans (hId' a h₀'.le h₁'.le hr').symm
        rw [(hR a (ht.le.trans h₀'.le) h₁'.le hr').1,hEq',
          (hR' a (ht.le.trans h₀'.le) h₁'.le hr').1]
      have hAux : Q p ∈ (P'.realize hχ hz').patch := by
        rw [hEq]
        exact ⟨hPatch'.1,hPatch'.2,hPos'⟩
      have hCurl := flight_curl_germ (P.realize hχ hz) (P'.realize hχ hz')
        ⟨hPatch.1,hPatch.2,hPos⟩ hAux hGerm Barriers.modes m
        (faceWardVariation (P.realize hχ hz) w).1
      simp only [stationWaveLoad,ite_eq_left hr,(hR p ht' h₁.le hr).2 w m hm,
        (hR' p ht' h₁.le hr).2 w m hm,← hEq]
      exact congrArg (g p * ·) hCurl
    · simp [stationWaveLoad,image_eq_zero_of_notMem_tsupport hp]
  · simp [stationWaveLoad,hr]

end QG.Scalar.Fields
