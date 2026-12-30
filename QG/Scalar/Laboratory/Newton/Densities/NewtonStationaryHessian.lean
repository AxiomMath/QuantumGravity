import QG.Scalar.Laboratory.Newton.Densities.NewtonFreeHessian

/-! The Hessian of an analytic representative of the stationary action on a free test. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry (coordinates_smul xNorm_smul x_smul)
open QG.Scalar.Geometry.Dirichlet (Auxiliary FieldInput PhaseGradient StationaryEnergy)
open private ray_deriv hessian_along_curve action_analytic_zero flat_action_cross
  from QG.Scalar.Laboratory.Newton.Densities.NewtonFlatHessian
open private flat_action_free from QG.Scalar.Laboratory.Newton.Densities.NewtonFreeHessian
open private free_action_fderiv_agrees from QG.Scalar.Geometry.Dirichlet.ReducedSlope

set_option autoImplicit false
set_option synthInstance.maxSize 2048

/-- At the stationary vacuum, testing the mixed Hessian in a free direction
recovers the physical weak pairing of the two free amplitudes. -/
theorem newton_stationary_hessian {c : Constants} {B : StationaryEnergy c}
    (G : PhaseGradient B) {a : FieldInput → ℝ} (ha : AnalyticAt ℝ a 0) {ε : ℝ} (hε : 0 < ε)
    (hEq : ∀ y p, SmoothEnergy y → xNorm 2 y + ‖p‖ < ε →
      a (coordinates 2 y, p) = B.A (coordinates 2 y, p))
    {y v : Amp} (hy : SmoothEnergy y) (hv : SmoothEnergy v) (p : Auxiliary 2) :
    fderiv ℝ (fderiv ℝ a) 0 (coordinates 2 y, p) (coordinates 2 v, 0) =
      trialWeakPhasePair (trialStrongPoint (hy 2)) (trialStrongPoint (hv 2)) := by
  let z : FieldInput := (coordinates 2 y, p)
  let u : FieldInput := (coordinates 2 v, 0)
  have hA := action_analytic_zero B
  have hz := ray_deriv z
  have ht : Tendsto (fun t : ℝ => t • z) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using hz.continuousAt.tendsto
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, xNorm 2 (t • y) + ‖t • p‖ < ε := by
    let m (t : ℝ) := |t| * (xNorm 2 y + ‖p‖)
    have hm : Continuous m := by fun_prop
    have hm₀ : m 0 < ε := by simpa [m] using hε
    filter_upwards [hm.continuousAt.eventually (gt_mem_nhds hm₀)] with t ht'
    simpa only [m, mul_add, xNorm_smul t (hy 2), norm_smul, Real.norm_eq_abs] using ht'
  have heq : (fun t : ℝ => fderiv ℝ a (t • z) u) =ᶠ[𝓝 0]
      (fun t : ℝ => fderiv ℝ B.A (t • z) u) := by
    filter_upwards [ht.eventually ha.eventually_analyticAt, ht.eventually hA.eventually_analyticAt,
      hsmall] with t hat hAt hst
    have hcoord : (coordinates 2 (t • y), t • p) = t • z := by
      rw [coordinates_smul t (hy 2)]
      rfl
    rw [← hcoord] at hat hAt ⊢
    exact (free_action_fderiv_agrees hEq (fun m => x_smul t (hy m)) hv (t • p) hst
      hat.differentiableAt hAt.differentiableAt).symm
  have haD := hessian_along_curve ha hz (zero_smul ℝ z) u
  have hAD := hessian_along_curve hA hz (zero_smul ℝ z) u
  change fderiv ℝ (fderiv ℝ a) 0 z u = _
  rw [haD.unique (hAD.congr_of_eventuallyEq heq),
    show z = ((coordinates 2 y, 0) : FieldInput) + (0, p) by simp [z],
    map_add, _root_.add_apply, flat_action_cross B hv p, add_zero]
  exact flat_action_free G hy (hv 2)

end QG.Scalar.Laboratory
