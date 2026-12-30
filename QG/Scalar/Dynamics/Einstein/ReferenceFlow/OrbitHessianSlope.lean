import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitHessianChord

/-! `sp:II:dy:fit-theorem`. Identify the Hessian on one fixed variation by comparing the
gradient at two nearby exact points. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open Scattering Geometry.Dirichlet QG.Scalar.Laboratory
open private weakHilbert weakNorm weakNorm_nonneg
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- Take the physical-scale limit at a fixed nonzero difference step,
then use the uniform Taylor bound to send the step to zero. -/
theorem orbit_hessian_slope {p g : ℝ → E} {v w : E}
    (hp : HasDerivAt p v 0) (hg : HasDerivAt g w 0)
    {G : ℕ → E → E} {D K : ℝ}
    (hLin : ∀ᶠ n in atTop, ∀ u, weakNorm (fderiv ℝ (G n) (p 0) u) ≤ D * weakNorm u)
    (hTest : ∀ᶠ h in 𝓝 (0:ℝ),
      Tendsto (fun n => weakHilbert (G n (p h))) atTop (𝓝 (weakHilbert (g h))) ∧
      ∀ᶠ n in atTop,
        weakNorm (G n (p h) - G n (p 0) - fderiv ℝ (G n) (p 0) (p h - p 0)) ≤
          K * ‖p h - p 0‖ * weakNorm (p h - p 0)) :
    Tendsto (fun n => weakHilbert (fderiv ℝ (G n) (p 0) v)) atTop (𝓝 (weakHilbert w)) := by
  let a (h : ℝ) := h⁻¹ • (p h - p 0)
  let b (h : ℝ) := h⁻¹ • (g h - g 0)
  have ha : Tendsto a (𝓝[≠] 0) (𝓝 v) := by
    simpa only [a,zero_add] using hp.tendsto_slope_zero
  have hb : Tendsto b (𝓝[≠] 0) (𝓝 w) := by
    simpa only [b,zero_add] using hg.tendsto_slope_zero
  have hMove : Tendsto (fun h => ‖p h - p 0‖) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hA := tendsto_iff_dist_tendsto_zero.mp ((weakHilbert.continuous.tendsto _).comp ha)
  have hB := tendsto_iff_dist_tendsto_zero.mp ((weakHilbert.continuous.tendsto _).comp hb)
  have hPrice : Tendsto (fun h => D * weakNorm (v - a h) +
      K * ‖p h - p 0‖ * weakNorm (a h) + weakNorm (b h - w)) (𝓝[≠] 0) (𝓝 0) := by
    have hA' : Tendsto (fun h => weakNorm (v - a h)) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [weakNorm,Function.comp_apply,map_sub,dist_eq_norm,norm_sub_rev] using hA
    have hB' : Tendsto (fun h => weakNorm (b h - w)) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [weakNorm,Function.comp_apply,map_sub,dist_eq_norm] using hB
    have hU : Tendsto (fun h => weakNorm (a h)) (𝓝[≠] 0) (𝓝 (weakNorm v)) :=
      ((weakHilbert.continuous.tendsto _).comp ha).norm
    simpa only [mul_zero,zero_mul,add_zero] using
      ((hA'.const_mul D).add ((hMove.const_mul K).mul hU)).add hB'
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨h,hClose,hLimit,hR⟩ :=
    ((hPrice.eventually_lt_const (half_pos hε)).and
      (hTest.filter_mono nhdsWithin_le_nhds)).exists
  let A n := fderiv ℝ (G n) (p 0)
  let B (n : ℕ) := h⁻¹ • (G n (p h) - G n (p 0))
  have hConv : Tendsto (fun n => weakHilbert (B n)) atTop (𝓝 (weakHilbert (b h))) := by
    simpa only [B,b,map_smul,map_sub] using
      (hLimit.sub hTest.self_of_nhds.1).const_smul h⁻¹
  filter_upwards [hLin,hR,Metric.tendsto_nhds.mp hConv _ (half_pos hε)]
    with n hL hRem hDiff
  have hStep : weakNorm (A n (a h) - B n) ≤ K * ‖p h - p 0‖ * weakNorm (a h) := by
    have hEq : B n - A n (a h) =
        h⁻¹ • (G n (p h) - G n (p 0) - A n (p h - p 0)) := by
      rw [smul_sub,← map_smul]
    unfold weakNorm
    rw [map_sub,norm_sub_rev,← map_sub,hEq,map_smul,norm_smul]
    refine (mul_le_mul_of_nonneg_left hRem (norm_nonneg h⁻¹)).trans_eq ?_
    unfold a weakNorm
    rw [map_smul,norm_smul]
    ring
  have hFirst : dist (weakHilbert (A n v)) (weakHilbert (A n (a h))) ≤
      D * weakNorm (v-a h) := by
    rw [dist_eq_norm,← map_sub,← map_sub]
    exact hL _
  have hSecond : dist (weakHilbert (A n (a h))) (weakHilbert (B n)) ≤
      K * ‖p h - p 0‖ * weakNorm (a h) := by
    rwa [dist_eq_norm,← map_sub]
  have hThird : dist (weakHilbert (b h)) (weakHilbert w) = weakNorm (b h - w) := by
    rw [dist_eq_norm,weakNorm,map_sub]
  have hLeft := (dist_triangle _ (weakHilbert (A n (a h))) _).trans (add_le_add hFirst hSecond)
  have hRight := dist_triangle (weakHilbert (B n)) (weakHilbert (b h)) (weakHilbert w)
  change dist (weakHilbert (A n v)) (weakHilbert w) < ε
  refine (dist_triangle _ (weakHilbert (B n)) _).trans_lt ?_
  linarith only [hLeft,hRight,hThird,hClose,hDiff]

end QG.Scalar.Dynamics.Einstein
