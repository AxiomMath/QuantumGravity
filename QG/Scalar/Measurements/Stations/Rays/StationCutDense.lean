import QG.Scalar.Measurements.Stations.Rays.StationCapDense
import QG.Scalar.Measurements.Stations.Rays.StationCapCanonical

/-! Smooth equatorial data are dense in the cut energy with the rim fixed. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationCutDense {b : ℝ} (hb : 0 < b) (n : ℕ) {f p : ℝ → ℝ}
    (hf : ∀ x ∈ Icc 0 b, ContDiffAt ℝ 1 f x) (h₀ : f 0 = 0)
    (hp : ContinuousOn p (Icc 0 b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g q : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ q ∧
      (∃ δ > (0:ℝ), ∀ x < δ, g x = 0 ∧ q x = 0) ∧ g b = f b ∧
      stationCapData b n (f-g) (p-q) < ε := by
  obtain ⟨g, hg, ⟨δg, hδg, hOffg⟩, hRim, hIntg, hErrorg⟩ :=
    stationCapDense hb n hf h₀ (half_pos hε)
  let clamp (x : ℝ) := min b (max 0 x)
  let pExt := p ∘ clamp
  have hClamp : Continuous clamp := continuous_const.min (continuous_const.max continuous_id)
  have hExt : Continuous pExt :=
    hp.comp_continuous hClamp fun x => ⟨le_min hb.le (le_max_left 0 x), min_le_left b _⟩
  have hRead (x : ℝ) (hx : x ∈ Icc 0 b) : pExt x = p x := by
    simp only [pExt, Function.comp_apply, clamp, max_eq_right hx.1, min_eq_right hx.2]
  let P (x : ℝ) := ∫ t in (0:ℝ)..x, pExt t
  have hDerivative (x : ℝ) : HasDerivAt P (pExt x) x :=
    intervalIntegral.integral_hasDerivAt_right (hExt.intervalIntegrable 0 x)
      (hExt.stronglyMeasurableAtFilter volume (𝓝 x)) hExt.continuousAt
  have hP : ContDiff ℝ 1 P := by
    rw [contDiff_one_iff_deriv, funext (fun x => (hDerivative x).deriv)]
    exact ⟨fun x => (hDerivative x).differentiableAt, hExt⟩
  have hP₀ : P 0 = 0 := intervalIntegral.integral_same
  obtain ⟨v, hv, ⟨δv, hδv, hOffv⟩, _, _, hErrorv⟩ :=
    stationCapDense hb 0 (fun _ _ => hP.contDiffAt) hP₀ (half_pos hε)
  let q := deriv v
  have hq : ContDiff ℝ ∞ q := (contDiff_infty_iff_deriv.mp hv).2
  have hOffq (x : ℝ) (hx : x < δv) : q x = 0 := by
    have hEq : v =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) :=
      (isOpen_Iio.eventually_mem (show x ∈ Iio δv from hx)).mono fun t ht => hOffv t ht
    exact hEq.deriv_eq.trans (deriv_const x (0 : ℝ))
  have hIntq : IntervalIntegrable (fun x => ((p-q) x)^2) volume 0 b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb.le]
    exact (hp.sub hq.continuous.continuousOn).pow 2
  have hErrorq : (∫ x in (0:ℝ)..b, ((p-q) x)^2) < ε/2 := by
    refine lt_of_eq_of_lt (intervalIntegral.integral_congr_Ioo_of_le hb.le ?_) hErrorv
    intro x hx
    change ((p-q) x)^2 = Area.Cone.degreeDensity 0 (P-v) x
    rw [Area.Cone.degreeDensity, deriv_sub (hDerivative x).differentiableAt
      (hv.differentiable (by simp) x), (hDerivative x).deriv, hRead x (Ioo_subset_Icc_self hx)]
    simp [q]
  refine ⟨g, q, hg, hq, ⟨min δg δv, lt_min hδg hδv, fun x hx => ?_⟩, hRim, ?_⟩
  · exact ⟨hOffg x (hx.trans_le (min_le_left _ _)), hOffq x (hx.trans_le (min_le_right _ _))⟩
  · rw [stationCapData, intervalIntegral.integral_add hIntq hIntg]
    linarith only [hErrorq, hErrorg]

end QG.Scalar.Measurements.Stations
