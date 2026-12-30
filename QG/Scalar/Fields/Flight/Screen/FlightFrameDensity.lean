import QG.Scalar.Geometry.Dirichlet.CandidateRay
import QG.Scalar.Geometry.Dirichlet.StationaryEnergy

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

theorem flight_frame_density {c : Constants} (B : StationaryEnergy c)
    {y v w : Amp} (hy : SmoothEnergy y) (hv : SmoothEnergy v) (hw : SmoothEnergy w)
    {p : Auxiliary 2} (hp : xNorm 2 y + ‖p‖ < 2 * B.radius) (a b : Auxiliary 2) :
    let J := fun (z : Amp) (u : Auxiliary 2) => ∫ x, densityRatePair c
      (baseDensityValues c z (realizeAux u) x)
      (baseDensityRates c z (realizeAux u) x) (baseDensityRates c z (realizeAux u) x)
    HasDerivAt (fun t : ℝ => deriv (fun s : ℝ =>
      J (y + t • v + s • w) (p + t • a + s • b)) 0)
      (fderiv ℝ (fderiv ℝ B.A) (coordinates 2 y,p) (coordinates 2 v,a) (coordinates 2 w,b)) 0 := by
  intro J
  have analytic {z : Amp} {u : Auxiliary 2} (hz : X 2 z)
      (hsize : xNorm 2 z + ‖u‖ < 2 * B.radius) :
      AnalyticAt ℝ B.A (coordinates 2 z,u) := by
    apply B.action_analytic
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    exact (max_le ((coordinates_norm_le_xNorm hz).trans
      (le_add_of_nonneg_right (norm_nonneg u))) (le_add_of_nonneg_left (xNorm_nonneg 2 z))).trans_lt hsize
  have hBase := analytic (hy 2) hp
  have hPath := candidateRay_coordinate_deriv (hy 2) (hv 2) p a
  have hOuter := hBase.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hPath (by simp)
  let eval := ContinuousLinearMap.apply ℝ ℝ ((coordinates 2 w,b) : FieldInput)
  apply (eval.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hOuter).congr_of_eventuallyEq
  filter_upwards [candidateRay_eventually_small (b := a) (hy 2) (hv 2) hp] with t ht
  have hSmooth : SmoothEnergy (y + t • v) := fun n => x_add (hy n) (x_smul t (hv n))
  have hInner := (analytic (hSmooth 2) ht).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) (candidateRay_coordinate_deriv (hSmooth 2) (hw 2) (p + t • a) b) (by simp)
  have hIntegral : (fun s : ℝ => J (y + t • v + s • w) (p + t • a + s • b)) =ᶠ[𝓝 0]
      (fun s : ℝ => B.A (coordinates 2 (y + t • v + s • w),p + t • a + s • b)) := by
    filter_upwards [candidateRay_eventually_small (b := b) (hSmooth 2) (hw 2) ht] with s hs
    exact (B.action_integral _ _ (fun n => x_add (hSmooth n) (x_smul s (hw n))) hs).symm
  exact (hInner.congr_of_eventuallyEq hIntegral).deriv

end QG.Scalar.Fields
