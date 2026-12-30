import QG.Scalar.Laboratory.Newton.Flow.NewtonVelocityAccuracy
import QG.Scalar.Fields.Operators.Infrared

/-! Lifting a strong operator to physical amplitudes along a weakly differentiable curve. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open QG.Scalar.Geometry (coordinates_smul x_add x_smul)
open private trialScreen from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private ampLp_real_smul from QG.Scalar.Fields.Operators.Infrared

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

private abbrev E := ↥freeSpace

/-- Choose an order-two physical amplitude for the action of a strong operator. -/
def highPhaseLift (A : E →L[ℝ] E) (x : Amp) : Amp :=
  (freeSpace_realize (A (newtonPoint x)).property).choose

theorem high_phase_lift_X (A : E →L[ℝ] E) (x : Amp) :
    X 2 (highPhaseLift A x) :=
  (freeSpace_realize (A (newtonPoint x)).property).choose_spec.1

theorem high_phase_lift_point (A : E →L[ℝ] E) (x : Amp) :
    newtonPoint (highPhaseLift A x) = A (newtonPoint x) := by
  rw [newton_point_eq (high_phase_lift_X A x)]
  exact Subtype.ext (freeSpace_realize (A (newtonPoint x)).property).choose_spec.2

private theorem high_phase_slope_error {z : ℝ → Amp} (hz : ∀ t, X 2 (z t))
    {v : Amp} (hv : X 2 v) (s t : ℝ) :
    weakNorm (slope (fun r => newtonPoint (z r)) s t - newtonPoint v) =
      ‖slope (fun r => ampLp (z r)) s t - ampLp v‖ := by
  let d : Amp := (t - s)⁻¹ • (z t - z s)
  have hDiff := x_sub (hz t) (hz s)
  have hd : X 2 d := x_smul _ hDiff
  have hPoint : newtonPoint d = slope (fun r => newtonPoint (z r)) s t := by
    rw [show d = (t - s)⁻¹ • (z t - z s) from rfl, slope_def_module]
    simp only [newtonPoint, coordinates_smul _ hDiff, coordinates_sub (hz t) (hz s),
      map_smul, map_sub]
  have hLp : ampLp d = slope (fun r => ampLp (z r)) s t := by
    rw [show d = (t - s)⁻¹ • (z t - z s) from rfl, slope_def_module,
      ampLp_real_smul _ (amplitude_norm_of_X hDiff).1,
      ampLp_sub (amplitude_norm_of_X (hz t)).1 (amplitude_norm_of_X (hz s)).1]
  rw [← hPoint, ← hLp, newton_point_distance hd hv,
    ← ampLp_sub (amplitude_norm_of_X hd).1 (amplitude_norm_of_X hv).1,
    ampLp_norm (amplitude_norm_of_X (x_sub hd hv)).1]

private local instance : NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance : NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace

/-- The physical product rule for a strongly differentiable family of operators
with a uniform local weak bound and a label differentiable in physical L². -/
theorem high_phase_lift_hasDerivAt {A : ℝ → E →L[ℝ] E} {B : E →L[ℝ] E}
    {z : ℝ → Amp} {v : Amp} {s C : ℝ}
    (hA : HasDerivAt A B s)
    (hBound : ∀ᶠ t in 𝓝[≠] s, ∀ x : E, weakNorm (A t x) ≤ C * weakNorm x)
    (hz : ∀ t, X 2 (z t)) (hv : X 2 v)
    (hz' : HasDerivAt (fun t => ampLp (z t)) (ampLp v) s) :
    HasDerivAt (fun t => ampLp (highPhaseLift (A t) (z t)))
      (ampLp (highPhaseLift (A s) v) + ampLp (highPhaseLift B (z s))) s := by
  let p (t : ℝ) := newtonPoint (z t)
  let u := newtonPoint v
  let y (t : ℝ) := highPhaseLift (A t) (z t)
  let w := highPhaseLift (A s) v + highPhaseLift B (z s)
  have hy (t : ℝ) : X 2 (y t) := high_phase_lift_X _ _
  have hw : X 2 w := x_add (high_phase_lift_X _ _) (high_phase_lift_X _ _)
  have hyPoint (t : ℝ) : newtonPoint (y t) = A t (p t) := high_phase_lift_point _ _
  have hwPoint : newtonPoint w = A s u + B (p s) := by
    simp only [w, newton_point_add (high_phase_lift_X _ _) (high_phase_lift_X _ _),
      high_phase_lift_point, u, p]
  have hwLp : ampLp w = ampLp (highPhaseLift (A s) v) + ampLp (highPhaseLift B (z s)) :=
    ampLp_add (amplitude_norm_of_X (high_phase_lift_X _ _)).1
      (amplitude_norm_of_X (high_phase_lift_X _ _)).1
  have hInput : Tendsto (fun t => weakNorm (slope p s t - u)) (𝓝[≠] s) (𝓝 0) := by
    have h := tendsto_iff_dist_tendsto_zero.mp hz'.tendsto_slope
    simpa only [dist_eq_norm, ← high_phase_slope_error hz hv, p, u] using h
  have hFirst : Tendsto (fun t => weakHilbert (A t (slope p s t - u))) (𝓝[≠] s) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hUpper : Tendsto (fun t => C * weakNorm (slope p s t - u)) (𝓝[≠] s) (𝓝 0) := by
      simpa only [mul_zero] using hInput.const_mul C
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hBound.mono fun t ht => ht (slope p s t - u)) hUpper
  let test (x : E) := weakHilbert.comp (ContinuousLinearMap.apply ℝ E x)
  have hTest {R : ℝ → E →L[ℝ] E} {D : E →L[ℝ] E}
      (hR : Tendsto R (𝓝[≠] s) (𝓝 D)) (x : E) :
      Tendsto (fun t => weakHilbert ((R t - D) x)) (𝓝[≠] s) (𝓝 0) := by
    have hR₀ : Tendsto (fun t => R t - D) (𝓝[≠] s) (𝓝 0) := by
      simpa only [sub_self] using hR.sub (tendsto_const_nhds (x := D))
    have h := (test x).continuous.continuousAt.tendsto.comp hR₀
    rw [map_zero] at h
    simpa only [Function.comp_def, test, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply] using h
  have hSecond := hTest (hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) u
  have hThird := hTest hA.tendsto_slope (p s)
  have hSplit (t : ℝ) :
      slope (fun r => newtonPoint (y r)) s t - newtonPoint w =
        A t (slope p s t - u) + (A t - A s) u + (slope A s t - B) (p s) := by
    have hSlope : slope A s t (p s) = (t - s)⁻¹ • (A t (p s) - A s (p s)) := rfl
    rw [sub_apply, sub_apply, hSlope]
    simp only [slope_def_module, hyPoint, hwPoint, map_sub, map_smul, smul_sub]
    abel
  rw [← hwLp, hasDerivAt_iff_tendsto_slope, tendsto_iff_dist_tendsto_zero]
  have hSum := tendsto_zero_iff_norm_tendsto_zero.mp
    (show Tendsto _ (𝓝[≠] s) (𝓝 0) from by simpa only [add_zero] using (hFirst.add hSecond).add hThird)
  refine hSum.congr fun t => ?_
  rw [dist_eq_norm, ← high_phase_slope_error hy hw, hSplit]
  simp only [weakNorm, map_add]

end QG.Scalar.Fields
