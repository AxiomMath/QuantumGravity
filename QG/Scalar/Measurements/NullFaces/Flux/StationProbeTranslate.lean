import QG.Scalar.Measurements.NullFaces.Flux.StationProbeCurl
import QG.Canonical.Faces

/-! Translation of the original odd curl between matching Bondi charts. -/

noncomputable section

open Filter QG.ScalarModel
open QG.ScalarModel.Null (Harmonics ModeIndex QuotientPoint radialMap polarFrame)
open QG.Canonical.Null (Diamond tangentMix)
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory

set_option autoImplicit false

/-- A time translation of a Bondi chart germ preserves the scalar odd curl. -/
theorem stationProbeCurl_translate {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {z : Label} {b B : ℝ} (D : Diamond e b z) (E : Diamond e B z) {s r : ℝ}
    (hD : ((0,r) : QuotientPoint) ∈ D.patch)
    (hE : ((s,r) : QuotientPoint) ∈ E.patch)
    (hQ : D.q =ᶠ[𝓝 (0,r)] fun p => E.q (p.1+s,p.2))
    (H : Harmonics) (j : ModeIndex) (h : Metric4) :
    stationProbeCurl D H j h (0,r) = stationProbeCurl E H j h (s,r) := by
  let T (p : QuotientPoint) := p + (s,0)
  have hTranslate (p : QuotientPoint) : T p = (p.1+s,p.2) := by
    ext <;> simp [T]
  have hCenter : T (0,r) = (s,r) := by rw [hTranslate, zero_add]
  have hQ' : D.q =ᶠ[𝓝 (0,r)] fun p => E.q (T p) :=
    hQ.mono fun p hp => by simpa only [hTranslate] using hp
  have hGeom : ∀ᶠ p in 𝓝 (0,r),
      (∀ n, radialMap D.q p n = radialMap E.q (T p) n) ∧
      (∀ n v u, polarFrame D.q p n v u = polarFrame E.q (T p) n v u) := by
    filter_upwards [hQ'.eventually_nhds] with p hp
    have hLocal : D.q =ᶠ[𝓝 p] fun a => E.q (T a) := hp
    refine ⟨fun n => ?_, fun n v u => ?_⟩
    · simp only [radialMap, hLocal.eq_of_nhds]
    · have hRadial : (fun a => radialMap D.q a n) =ᶠ[𝓝 p]
          (fun a => radialMap E.q (T a) n) :=
        hLocal.mono fun a ha => by simp only [radialMap, ha]
      have hDeriv : fderiv ℝ (fun a => radialMap D.q a n) p =
          fderiv ℝ (fun a => radialMap E.q a n) (T p) :=
        hRadial.fderiv_eq.trans (fderiv_comp_add_right (𝕜 := ℝ)
          (f := fun a => radialMap E.q a n) (x := p) ((s,0) : QuotientPoint))
      simp only [polarFrame, hDeriv, hLocal.eq_of_nhds]
  have hk : D.k (0,r) = E.k (s,r) := by
    let n := axis 0
    have hn : ‖n‖ = 1 := by simp [n, axis]
    have hMetricD := ((D.chart.2.2.2 (0,r) hD).2.2.2.2 n hn).2 (1,0) (0,1) 0 0
    have hMetricE := ((E.chart.2.2.2 (s,r) hE).2.2.2.2 n hn).2 (1,0) (0,1) 0 0
    obtain ⟨hRad, hFrame⟩ := hGeom.self_of_nhds
    rw [hCenter] at hRad hFrame
    simp [hRad, hFrame] at hMetricD
    simp at hMetricE
    exact neg_injective (hMetricD.symm.trans hMetricE)
  have hMixed (v : QuotientPoint) : stationProbeMixed D H j h v =ᶠ[𝓝 (0,r)]
      fun p => stationProbeMixed E H j h v (T p) := by
    filter_upwards [hGeom] with p hp
    obtain ⟨hRad, hFrame⟩ := hp
    simp only [stationProbeMixed, tangentMix, hRad, hFrame, hTranslate]
  have hRadial : Tendsto (fun t : ℝ => ((0 : ℝ),t)) (𝓝 r) (𝓝 (0,r)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hTime : Tendsto (fun t : ℝ => (t,r)) (𝓝 0) (𝓝 (0,r)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hR : deriv (fun t => stationProbeMixed D H j h (1,0) (0,t)) r =
      deriv (fun t => stationProbeMixed E H j h (1,0) (s,t)) r := by
    simpa only [Function.comp_def, hTranslate, zero_add] using
      ((hMixed (1,0)).comp_tendsto hRadial).deriv_eq
  have hU : deriv (fun t => stationProbeMixed D H j h (0,1) (t,r)) 0 =
      deriv (fun t => stationProbeMixed E H j h (0,1) (t,r)) s := by
    calc
      _ = deriv (fun t => stationProbeMixed E H j h (0,1) (t+s,r)) 0 := by
        simpa only [Function.comp_def, hTranslate] using
          ((hMixed (0,1)).comp_tendsto hTime).deriv_eq
      _ = _ := by
        simpa only [zero_add] using
          deriv_comp_add_const (fun t : ℝ => stationProbeMixed E H j h (0,1) (t,r)) s 0
  simp only [stationProbeCurl, hR, hU, hk]

end QG.Scalar.Laboratory
