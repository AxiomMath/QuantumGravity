import QG.Scalar.Geometry.Dirichlet.ReducedSlope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! At the flat stationary graph, the action Hessian has zero mixed block. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Canonical.BH.RegularFlow
open QG.Scalar.Geometry (coordinates_smul energy_ray_ball xNorm_zero x_smul x_zero)
open QG.Scalar.Geometry.Dirichlet (Auxiliary FieldInput StationaryEnergy)
open private stationary_action_aux_fderiv from QG.Scalar.Geometry.Dirichlet.ReducedSlope

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private theorem ray_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : E) :
    HasDerivAt (fun t : ℝ => t • u) u 0 := by
  simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const u

private theorem hessian_along_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → ℝ} (ha : AnalyticAt ℝ a 0) {g : ℝ → E} {u : E}
    (hg : HasDerivAt g u 0) (hg₀ : g 0 = 0) (v : E) :
    HasDerivAt (fun t => fderiv ℝ a (g t) v) (fderiv ℝ (fderiv ℝ a) 0 u v) 0 := by
  have h := ha.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg hg₀.symm
  simpa only [Function.comp_apply, map_zero, add_zero] using
    h.clm_apply (hasDerivAt_const (0 : ℝ) v)

private theorem smooth_ray_in_ball {r : ℝ} (hr : 0 < r) {y : Amp} (hy : X 2 y) :
    ∀ᶠ t : ℝ in 𝓝 0, inBall r (t • y) := by
  have h₀ : inBall r (0 : Amp) := ⟨x_zero _, by simpa only [xNorm_zero] using hr⟩
  simpa only [zero_add] using energy_ray_ball h₀ hy

private theorem action_analytic_zero {c : Constants} (B : StationaryEnergy c) :
    AnalyticAt ℝ B.A 0 :=
  B.action_analytic 0 (Metric.mem_ball_self (mul_pos (by norm_num) B.positive))

private theorem stationary_graph_ray {c : Constants} (B : StationaryEnergy c) (q : Phase) :
    HasDerivAt (fun t : ℝ => ((t • q, B.w (t • q)) : FieldInput)) (q, 0) 0 := by
  have h := ray_deriv q
  have hw : HasDerivAt (fun t : ℝ => B.w (t • q)) ((0 : Phase →L[ℝ] Auxiliary 2) q) 0 :=
    B.graph_flat.comp_hasDerivAt_of_eq 0 h (by simp)
  rw [_root_.zero_apply] at hw
  exact h.prodMk hw

private theorem flat_action_cross {c : Constants} (B : StationaryEnergy c)
    {v : Amp} (hv : SmoothEnergy v) (p : Auxiliary 2) :
    fderiv ℝ (fderiv ℝ B.A) 0 (0, p) (coordinates 2 v, 0) = 0 := by
  have hA := action_analytic_zero B
  have hD := hessian_along_curve hA (stationary_graph_ray B (coordinates 2 v))
    (by simp [B.graph_zero]) ((0, p) : FieldInput)
  have hzero : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 0]
      (fun t : ℝ => fderiv ℝ B.A (t • coordinates 2 v, B.w (t • coordinates 2 v)) (0, p)) := by
    filter_upwards [smooth_ray_in_ball B.positive (hv 2)] with t ht
    have h := stationary_action_aux_fderiv B ht (fun m => x_smul t (hv m)) p
    simpa only [coordinates_smul t (hv 2)] using h.symm
  have hcross := (hD.congr_of_eventuallyEq hzero).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hsym : ContDiffAt ℝ 2 B.A 0 := hA.contDiffAt
  exact (hsym.isSymmSndFDerivAt (by norm_num) (0, p) (coordinates 2 v, 0)).trans hcross

end QG.Scalar.Laboratory
