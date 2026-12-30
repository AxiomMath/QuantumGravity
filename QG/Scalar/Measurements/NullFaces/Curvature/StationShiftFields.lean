import QG.Scalar.Measurements.NullFaces.Flux.FaceAffine
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeTranslate

/-! A constant translation of a chart clock preserves its geometry, raw fields, and odd curl. -/

noncomputable section

open Filter Set QG.ScalarModel QG.Canonical.Null
open QG.ScalarModel.Null (Harmonics ModeIndex QuotientPoint radialMap polarFrame)
open scoped Topology InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory

set_option autoImplicit false

theorem stationShiftGeometry {D E : QuotientPoint → QuotientPoint}
    {a : QuotientPoint} {s : ℝ} (hq : D =ᶠ[𝓝 a] fun p => E (p.1+s,p.2)) :
    ∀ᶠ p in 𝓝 a,
      (∀ n, radialMap D p n = radialMap E (p.1+s,p.2) n) ∧
        (∀ n v u, polarFrame D p n v u = polarFrame E (p.1+s,p.2) n v u) := by
  let T (p : QuotientPoint) := p + (s,0)
  have hTranslate (p : QuotientPoint) : T p = (p.1+s,p.2) := by
    ext <;> simp [T]
  have hq' : D =ᶠ[𝓝 a] fun p => E (T p) := by simpa only [hTranslate] using hq
  filter_upwards [hq'.eventually_nhds] with p hp
  have hLocal : D =ᶠ[𝓝 p] fun q => E (T q) := hp
  rw [← hTranslate p]
  refine ⟨fun n => ?_, fun n v u => ?_⟩
  · simp only [radialMap, hLocal.eq_of_nhds]
  · have hRadial : (fun q => radialMap D q n) =ᶠ[𝓝 p] fun q => radialMap E (T q) n :=
      hLocal.mono fun q hq => by simp only [radialMap, hq]
    have hDeriv : fderiv ℝ (fun q => radialMap D q n) p =
        fderiv ℝ (fun q => radialMap E q n) (T p) :=
      hRadial.fderiv_eq.trans (fderiv_comp_add_right (𝕜 := ℝ)
        (f := fun q => radialMap E q n) (x := p) ((s,0) : QuotientPoint))
    simp only [polarFrame, hDeriv, hLocal.eq_of_nhds]

theorem stationShiftFields {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b t : ℝ} {z : Label} (D : Canonical.Null.Diamond e b z) (E : Canonical.Null.Diamond e t z)
    {a : QuotientPoint} {s : ℝ} (ha : a ∈ D.patch) (he : (a.1+s,a.2) ∈ E.patch)
    (hq : D.q =ᶠ[𝓝 a] fun p => E.q (p.1+s,p.2)) :
    (D.k =ᶠ[𝓝 a] fun p => E.k (p.1+s,p.2)) ∧
    (D.V =ᶠ[𝓝 a] fun p => E.V (p.1+s,p.2)) ∧
    (D.φ =ᶠ[𝓝 a] fun p => E.φ (p.1+s,p.2)) := by
  have hD := D.chart.1.eventually_mem ha
  have hTranslate : Continuous (fun p : QuotientPoint => (p.1+s,p.2)) :=
    (continuous_fst.add continuous_const).prodMk continuous_snd
  have hE : ∀ᶠ p in 𝓝 a, (p.1+s,p.2) ∈ E.patch :=
    hTranslate.continuousAt.eventually (E.chart.1.eventually_mem he)
  have hFields : ∀ᶠ p in 𝓝 a,
      D.k p = E.k (p.1+s,p.2) ∧ D.V p = E.V (p.1+s,p.2) ∧ D.φ p = E.φ (p.1+s,p.2) := by
    filter_upwards [stationShiftGeometry hq, hD, hE] with p hGeom hpD hpE
    obtain ⟨hRad, hFrame⟩ := hGeom
    let n := axis 0
    have hn : ‖n‖ = 1 := by simp [n, axis]
    obtain ⟨hPos, hRadius, _, _, hChartD⟩ := D.chart.2.2.2 p hpD
    obtain ⟨hPhiD, hMetricD⟩ := hChartD n hn
    obtain ⟨hPhiE, hMetricE⟩ := (E.chart.2.2.2 (p.1+s,p.2) hpE).2.2.2.2 n hn
    have hMetric (v w : QuotientPoint) :
        -D.k p * (D.V p/p.2*v.1*w.1 + v.1*w.2 + v.2*w.1) =
        -E.k (p.1+s,p.2) * (E.V (p.1+s,p.2)/p.2*v.1*w.1 + v.1*w.2 + v.2*w.1) := by
      have hRead := hMetricD v w 0 0
      rw [hRad n, hFrame n v 0, hFrame n w 0] at hRead
      simpa using hRead.symm.trans (hMetricE v w 0 0)
    have hk : D.k p = E.k (p.1+s,p.2) := neg_injective (by simpa using hMetric (1,0) (0,1))
    have hScaled := hMetric (1,0) (1,0)
    rw [← hk] at hScaled
    have hV : D.V p = E.V (p.1+s,p.2) := (div_left_inj' hRadius.ne').mp
      (mul_left_cancel₀ (neg_ne_zero.mpr hPos.ne') (by simpa using hScaled))
    rw [hRad n] at hPhiD
    exact ⟨hk, hV, hPhiD.symm.trans hPhiE⟩
  exact ⟨hFields.mono fun _ hp => hp.1, hFields.mono fun _ hp => hp.2.1,
    hFields.mono fun _ hp => hp.2.2⟩

theorem stationShiftCurl {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b t : ℝ} {z : Label} (D : Canonical.Null.Diamond e b z) (E : Canonical.Null.Diamond e t z)
    {a : QuotientPoint} {s : ℝ} (ha : a ∈ D.patch) (he : (a.1+s,a.2) ∈ E.patch)
    (hq : D.q =ᶠ[𝓝 a] fun p => E.q (p.1+s,p.2))
    (H : Harmonics) (j : ModeIndex) (h : Metric4) :
    stationProbeCurl D H j h a = stationProbeCurl E H j h (a.1+s,a.2) := by
  have hk := (stationShiftFields D E ha he hq).1.eq_of_nhds
  have hMixed (v : QuotientPoint) : stationProbeMixed D H j h v =ᶠ[𝓝 a]
      fun p => stationProbeMixed E H j h v (p.1+s,p.2) := by
    filter_upwards [stationShiftGeometry hq] with p hp
    obtain ⟨hRad, hFrame⟩ := hp
    simp only [stationProbeMixed, tangentMix, hRad, hFrame]
  have hRadial : Tendsto (fun r : ℝ => (a.1,r)) (𝓝 a.2) (𝓝 a) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hTime : Tendsto (fun u : ℝ => (u,a.2)) (𝓝 a.1) (𝓝 a) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hR : deriv (fun r => stationProbeMixed D H j h (1,0) (a.1,r)) a.2 =
      deriv (fun r => stationProbeMixed E H j h (1,0) (a.1+s,r)) a.2 := by
    simpa only [Function.comp_def] using ((hMixed (1,0)).comp_tendsto hRadial).deriv_eq
  have hU : deriv (fun u => stationProbeMixed D H j h (0,1) (u,a.2)) a.1 =
      deriv (fun u => stationProbeMixed E H j h (0,1) (u,a.2)) (a.1+s) := by
    calc
      _ = deriv (fun u => stationProbeMixed E H j h (0,1) (u+s,a.2)) a.1 := by
        simpa only [Function.comp_def] using ((hMixed (0,1)).comp_tendsto hTime).deriv_eq
      _ = _ := deriv_comp_add_const (fun u : ℝ => stationProbeMixed E H j h (0,1) (u,a.2)) s a.1
  simp only [stationProbeCurl, hR, hU, hk]

end QG.Scalar.Measurements.Stations
