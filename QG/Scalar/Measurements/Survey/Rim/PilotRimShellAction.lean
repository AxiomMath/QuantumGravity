import QG.Scalar.Geometry.Dirichlet.ReducedSlope

/-! The exact stationary action Hessian and its auxiliary correction. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open Filter
open scoped Topology

open private coordinates_mem_ball graph_action_analyticAt energy_fderiv_of_stationary
  stationary_action_aux_fderiv from QG.Scalar.Geometry.Dirichlet.ReducedSlope

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

private theorem actionHessian_along {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup M] [NormedSpace ℝ M]
    {F : E → ℝ} {g : M → E} {p : M} {D : M →L[ℝ] E}
    (hF : AnalyticAt ℝ F (g p)) (hg : HasFDerivAt g D p) (v : E) :
    HasFDerivAt (fun q => fderiv ℝ F (g q) v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp ((fderiv ℝ (fderiv ℝ F) (g p)).comp D)) p :=
  (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p
    (hF.fderiv.differentiableAt.hasFDerivAt.comp p hg)

/-- The actual reduced Hessian is the full action Hessian on a constrained
tangent and a free test. Its constrained tangent annihilates the auxiliary
tests in the same Hessian. -/
theorem StationaryEnergy.rimShell_actionHessian {c : Constants} (B : StationaryEnergy c)
    {y v w : Amp} (hy : inBall B.radius y) (hs : SmoothEnergy y)
    (hv : SmoothEnergy v) :
    let p := coordinates 2 y
    let q := coordinates 2 v
    let u := fderiv ℝ B.w p q
    let H := fderiv ℝ (fderiv ℝ B.A) (p,B.w p)
    fderiv ℝ (fderiv ℝ B.e) p q (coordinates 2 w) = H (q,u) (coordinates 2 w,0) ∧
      ∀ a : Auxiliary 2, H (q,u) (0,a) = 0 := by
  intro p q u H
  let g : Phase → FieldInput := fun z => (z, B.w z)
  let γ : ℝ → Phase := fun t => p + t • q
  have hγ : HasDerivAt γ q 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const q).const_add p
  have hγ₀ : γ 0 = p := by simp [γ]
  have hp : p ∈ Metric.ball (0 : Phase) B.radius := coordinates_mem_ball hy
  have hg := (ContinuousLinearMap.id ℝ Phase).hasFDerivAt.prodMk
    (B.graph_analytic p hp).differentiableAt.hasFDerivAt
  have hA : AnalyticAt ℝ B.A (g p) := graph_action_analyticAt B hy
  have hAlong (a : FieldInput) :
      HasDerivAt (fun t => fderiv ℝ B.A (g (γ t)) a) (H (q,u) a) 0 := by
    have hd := actionHessian_along hA hg a
    exact hd.comp_hasDerivAt_of_eq 0 hγ hγ₀.symm
  have hCoord (t : ℝ) : coordinates 2 (y + t • v) = γ t := by
    rw [coordinates_add hy.1 (x_smul t (hv 2)), coordinates_smul t (hv 2)]
  have he := (B.energy_analytic p hp).fderiv.differentiableAt.hasFDerivAt
  have he' : HasDerivAt (fun t => fderiv ℝ B.e (γ t) (coordinates 2 w))
      (fderiv ℝ (fderiv ℝ B.e) p q (coordinates 2 w)) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ (coordinates 2 w)).hasFDerivAt.comp_hasDerivAt 0
      (he.comp_hasDerivAt_of_eq 0 hγ hγ₀.symm)
  constructor
  · refine he'.unique ((hAlong (coordinates 2 w,0)).congr_of_eventuallyEq ?_)
    filter_upwards [energy_ray_ball hy (hv 2)] with t ht
    rw [← hCoord t]
    exact energy_fderiv_of_stationary B ht (fun m => x_add (hs m) (x_smul t (hv m))) _
  · intro a
    refine ((hAlong (0,a)).congr_of_eventuallyEq ?_).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    filter_upwards [energy_ray_ball hy (hv 2)] with t ht
    rw [← hCoord t]
    exact (stationary_action_aux_fderiv B ht (fun m => x_add (hs m) (x_smul t (hv m))) a).symm

/-- On the diagonal the correction is exactly minus the auxiliary
quadratic form on the first derivative of the stationary lift. -/
theorem StationaryEnergy.rimShell_actionDiagonal {c : Constants} (B : StationaryEnergy c)
    {y v : Amp} (hy : inBall B.radius y) (hs : SmoothEnergy y) (hv : SmoothEnergy v) :
    let p := coordinates 2 y
    let q := coordinates 2 v
    let u := fderiv ℝ B.w p q
    let H := fderiv ℝ (fderiv ℝ B.A) (p,B.w p)
    fderiv ℝ (fderiv ℝ B.e) p q q = H (q,0) (q,0) - H (0,u) (0,u) := by
  intro p q u H
  obtain ⟨h,ha⟩ := B.rimShell_actionHessian (w := v) hy hs hv
  have hh : ContDiffAt ℝ 2 B.A (p,B.w p) := (graph_action_analyticAt B hy).contDiffAt
  have hsym := hh.isSymmSndFDerivAt (by norm_num) (0,u) (q,0)
  have hadd : ((q,u) : FieldInput) = (q,0) + (0,u) := by simp
  change fderiv ℝ (fderiv ℝ B.e) p q q = _ at h
  change ∀ a : Auxiliary 2, H (q,u) (0,a) = 0 at ha
  change H (0,u) (q,0) = H (q,0) (0,u) at hsym
  rw [h, hadd, map_add, add_apply, hsym]
  have haux := ha u
  rw [hadd, map_add, add_apply] at haux
  linarith only [haux]


end QG.Scalar.Geometry.Dirichlet
