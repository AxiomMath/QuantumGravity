import QG.Scalar.Laboratory.Newton.Densities.NewtonFlatHessian
import QG.Scalar.Geometry.Normalization.WeakSlope
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinTaylorGradient

/-! The free block of the full action Hessian at the stationary vacuum. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry (coordinates_smul coordinates_zero xNorm_zero x_smul x_zero)
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy PhaseGradient)
open private ray_deriv hessian_along_curve smooth_ray_in_ball action_analytic_zero stationary_graph_ray
  from QG.Scalar.Laboratory.Newton.Densities.NewtonFlatHessian
open private energy_fderiv_of_stationary from QG.Scalar.Geometry.Dirichlet.ReducedSlope

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private theorem flat_action_free {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)
    {y v : Amp} (hy : SmoothEnergy y) (hv : X 2 v) :
    fderiv ℝ (fderiv ℝ B.A) 0 (coordinates 2 y, 0) (coordinates 2 v, 0) =
      trialWeakPhasePair (trialStrongPoint (hy 2)) (trialStrongPoint hv) := by
  have hA := hessian_along_curve (action_analytic_zero B) (stationary_graph_ray B (coordinates 2 y))
    (by simp [B.graph_zero]) (coordinates 2 v, 0)
  have hE := hessian_along_curve (B.energy_analytic 0 (Metric.mem_ball_self B.positive))
    (ray_deriv (coordinates 2 y)) (by simp) (coordinates 2 v)
  have heq : (fun t : ℝ => fderiv ℝ B.A (t • coordinates 2 y, B.w (t • coordinates 2 y))
      (coordinates 2 v, 0)) =ᶠ[𝓝 0]
      (fun t : ℝ => fderiv ℝ B.e (t • coordinates 2 y) (coordinates 2 v)) := by
    filter_upwards [smooth_ray_in_ball B.positive (hy 2)] with t ht
    have h := energy_fderiv_of_stationary B ht (fun m => x_smul t (hy m)) (coordinates 2 v)
    simpa only [coordinates_smul t (hy 2)] using h.symm
  rw [hA.unique (hE.congr_of_eventuallyEq heq)]
  have h₀ : inBall G.radius (0 : Amp) := ⟨x_zero _, by simpa only [xNorm_zero] using G.positive⟩
  have hFree := G.hessian_eq h₀ (hy 2) hv
  rw [coordinates_zero, realFrame_pair_congr (G.linearization_zero y (hy 2)) EventuallyEq.rfl] at hFree
  exact hFree.trans (trialWeakPhasePair_physical (hy 2) hv).symm

end QG.Scalar.Laboratory
