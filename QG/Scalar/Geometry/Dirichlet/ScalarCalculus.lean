import QG.Scalar.Geometry.Dirichlet.RateRealization
import QG.Geometry.Constraints.AnalyticSolve
import QG.Geometry.Constraints.SobFunctions

/-! Pointwise functional calculus in the homogeneous strong norm. The
smallness neighborhoods are in the Banach space and uniform in space. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.Geometry QG.ScalarModel

set_option synthInstance.maxSize 2048

private theorem quadratic_correction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E →L[ℝ] E) (L R : E × E →L[ℝ] E) :
    ∃ w : E → E, w 0 = 0 ∧ AnalyticAt ℝ w 0 ∧
      ∀ᶠ u in 𝓝 0, B (L (u,w u)) (R (u,w u)) = w u := by
  let H := L.prod R
  have ha := (B.analyticAt_bilinear (H 0)).comp (H.analyticAt 0)
  have hd : HasFDerivAt (fun z : E × E => B z.1 z.2) (0 : E × E →L[ℝ] E) (H 0) := by
    rw [map_zero]
    exact bilinear_deriv_at_zero B
  have h := hd.comp 0 H.hasFDerivAt
  rw [ContinuousLinearMap.zero_comp] at h
  obtain ⟨w, hw, hwA, he, _⟩ := analytic_fixed_point ha (by simp) h
  exact ⟨w,hw,hwA,he⟩

theorem scalar_reciprocal :
    ∃ r : ScalarCompletion 2 → ScalarCompletion 2, r 0 = 0 ∧ AnalyticAt ℝ r 0 ∧
      ∀ᶠ u in 𝓝 0, ∀ x, 1 + scalarValue x (r u) = (1 + scalarValue x u)⁻¹ := by
  let L := ContinuousLinearMap.fst ℝ (ScalarCompletion 2) (ScalarCompletion 2)
  let R := ContinuousLinearMap.snd ℝ (ScalarCompletion 2) (ScalarCompletion 2)
  obtain ⟨w,h0,ha,he⟩ := quadratic_correction scalarMul L (L - R)
  refine ⟨fun u => w u - u, by simp [h0], ha.sub analyticAt_id, ?_⟩
  filter_upwards [he] with u hu x
  change scalarMul u (u - w u) = w u at hu
  have h : scalarValue x u * (scalarValue x u - scalarValue x (w u)) = scalarValue x (w u) := by
    rw [← map_sub]
    exact (scalarMul_apply u (u - w u) x).symm.trans (congrArg (scalarValue x) hu)
  rw [map_sub]
  apply eq_inv_of_mul_eq_one_left
  linarith

theorem scalar_root :
    ∃ r : ScalarCompletion 2 → ScalarCompletion 2, r 0 = 0 ∧ AnalyticAt ℝ r 0 ∧
      ∀ᶠ u in 𝓝 0, ∀ x, 1 + scalarValue x (r u) = Real.sqrt (1 + scalarValue x u) := by
  let L := (1/2 : ℝ) • ContinuousLinearMap.fst ℝ (ScalarCompletion 2) (ScalarCompletion 2) +
    ContinuousLinearMap.snd ℝ (ScalarCompletion 2) (ScalarCompletion 2)
  obtain ⟨w,h0,ha,he⟩ := quadratic_correction ((-1/2 : ℝ) • scalarMul) L L
  let r := fun u => (1/2 : ℝ) • u + w u
  have hr : AnalyticAt ℝ r 0 := (analyticAt_id.const_smul (c := (1/2 : ℝ))).add ha
  have hr0 : r 0 = 0 := by simp [r, h0]
  let P := scalarDerivativeBCF [] (by simp)
  have hb : ∀ᶠ u in 𝓝 0, ‖P (r u)‖ < 1 :=
    (P.continuous.continuousAt.comp hr.continuousAt).norm.tendsto.eventually_lt_const
      (by simp [hr0])
  refine ⟨r, hr0, hr, ?_⟩
  filter_upwards [he, hb] with u hu hub x
  change (-1/2 : ℝ) • scalarMul (r u) (r u) = w u at hu
  have h : (-1/2 : ℝ) * (scalarValue x (r u) * scalarValue x (r u)) = scalarValue x (w u) := by
    have hs : scalarValue x (scalarMul (r u) (r u)) =
        scalarValue x (r u) * scalarValue x (r u) := scalarMul_apply _ _ x
    rw [← hs, ← smul_eq_mul, ← map_smul, hu]
  have hp : 0 ≤ 1 + scalarValue x (r u) := by
    have hn : ‖scalarValue x (r u)‖ < 1 := ((P (r u)).norm_coe_le_norm x).trans_lt hub
    linarith [(abs_lt.mp (show |scalarValue x (r u)| < 1 from hn)).1]
  have hh : scalarValue x (r u) = (1/2 : ℝ) * scalarValue x u + scalarValue x (w u) := by
    simp only [r, map_add, map_smul, smul_eq_mul]
  have hs : 1 + scalarValue x u = (1 + scalarValue x (r u)) ^ 2 := by linarith
  rw [hs, Real.sqrt_sq hp]

end QG.Scalar.Geometry.Dirichlet
