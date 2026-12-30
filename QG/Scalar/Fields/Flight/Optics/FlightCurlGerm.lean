import QG.Scalar.Measurements.NullFaces.Flux.StationProbeTranslate
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeCurl

/-! The odd curl at a common point depends only on the Bondi chart germ there. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel
open ScalarModel.Null (Harmonics ModeIndex QuotientPoint radialMap polarFrame)
open Canonical.Null (tangentMix)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem flight_curl_germ {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {d : ℝ} (D E : Canonical.Null.Diamond e d z) {p : QuotientPoint}
    (hD : p ∈ D.patch) (hE : p ∈ E.patch)
    (hQ : D.q =ᶠ[𝓝 p] E.q)
    (H : Harmonics) (m : ModeIndex) (h : Metric4) :
    QG.Scalar.Laboratory.stationProbeCurl D H m h p = QG.Scalar.Laboratory.stationProbeCurl E H m h p := by
  have hGeom : ∀ᶠ a in 𝓝 p,
      (∀ n, radialMap D.q a n = radialMap E.q a n) ∧
      (∀ n v u, polarFrame D.q a n v u = polarFrame E.q a n v u) := by
    filter_upwards [hQ.eventually_nhds] with a ha
    have hLocal : D.q =ᶠ[𝓝 a] E.q := ha
    refine ⟨fun n => ?_, fun n v u => ?_⟩
    · simp only [radialMap, hLocal.eq_of_nhds]
    · have hRadial : (fun b => radialMap D.q b n) =ᶠ[𝓝 a]
          (fun b => radialMap E.q b n) :=
        hLocal.mono fun b hb => by simp only [radialMap, hb]
      simp only [polarFrame, hRadial.fderiv_eq, hLocal.eq_of_nhds]
  have hk : D.k p = E.k p := by
    let n := axis 0
    have hn : ‖n‖ = 1 := by simp [n, axis]
    have hMetricD := ((D.chart.2.2.2 p hD).2.2.2.2 n hn).2 (1,0) (0,1) 0 0
    have hMetricE := ((E.chart.2.2.2 p hE).2.2.2.2 n hn).2 (1,0) (0,1) 0 0
    obtain ⟨hRad, hFrame⟩ := hGeom.self_of_nhds
    simp [hRad, hFrame] at hMetricD
    simp at hMetricE
    exact neg_injective (hMetricD.symm.trans hMetricE)
  have hMixed (v : QuotientPoint) : QG.Scalar.Laboratory.stationProbeMixed D H m h v =ᶠ[𝓝 p]
      QG.Scalar.Laboratory.stationProbeMixed E H m h v := by
    filter_upwards [hGeom] with a ha
    obtain ⟨hRad, hFrame⟩ := ha
    simp only [QG.Scalar.Laboratory.stationProbeMixed, tangentMix, hRad, hFrame]
  have hRadial : Tendsto (fun r : ℝ => (p.1,r)) (𝓝 p.2) (𝓝 p) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hTime : Tendsto (fun t : ℝ => (t,p.2)) (𝓝 p.1) (𝓝 p) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hR : deriv (fun r => QG.Scalar.Laboratory.stationProbeMixed D H m h (1,0) (p.1,r)) p.2 =
      deriv (fun r => QG.Scalar.Laboratory.stationProbeMixed E H m h (1,0) (p.1,r)) p.2 :=
    ((hMixed (1,0)).comp_tendsto hRadial).deriv_eq
  have hU : deriv (fun t => QG.Scalar.Laboratory.stationProbeMixed D H m h (0,1) (t,p.2)) p.1 =
      deriv (fun t => QG.Scalar.Laboratory.stationProbeMixed E H m h (0,1) (t,p.2)) p.1 :=
    ((hMixed (0,1)).comp_tendsto hTime).deriv_eq
  simp only [QG.Scalar.Laboratory.stationProbeCurl, hR, hU, hk]

end QG.Scalar.Fields
