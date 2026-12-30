import QG.Scalar.Geometry.Spacetime.HarmonicPullMetricJets

/-! The spatial time jet after harmonic normalization of a common restart slice. -/

noncomputable section

open Filter Matrix
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open ScalarModel Gauge

theorem fderiv_invCharts_eq {Y Z : Four → Four} {r : Space3}
    (hY : DifferentiableAt ℝ Y (0,r)) (hZ : DifferentiableAt ℝ Z (0,r))
    (hTrace : (fun w : Space3 => Y (0,w)) =ᶠ[𝓝 r] fun w => Z (0,w))
    (hNormal : fderiv ℝ Y (0,r) (1,0) = fderiv ℝ Z (0,r) (1,0)) :
    fderiv ℝ Y (0,r) = fderiv ℝ Z (0,r) := by
  let J : Space3 →L[ℝ] Four := ContinuousLinearMap.inr ℝ ℝ Space3
  have hJ : HasFDerivAt (fun w : Space3 => (0,w)) J r :=
    (hasFDerivAt_const (0 : ℝ) r).prodMk (hasFDerivAt_id r)
  have he := (hY.hasFDerivAt.comp r hJ).fderiv.symm.trans
    (hTrace.fderiv_eq.trans (hZ.hasFDerivAt.comp r hJ).fderiv)
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = v.1 • ((1,0) : Four) + (0,v.2) := by ext <;> simp
  have hsp : fderiv ℝ Y (0,r) (0,v.2) = fderiv ℝ Z (0,r) (0,v.2) :=
    DFunLike.congr_fun he v.2
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [map_add, map_smul, hNormal, hsp]

/-- Two normalizations of one flattened restart section share the induced
metric and scalar first jets needed for harmonic uniqueness. The only
metric time derivatives returned here are those of the spatial block. -/
theorem harmonicRestart_partialJets {Y Z : Four → Four} {g k : Metric4}
    {φ ψ : Function4} {r : Space3}
    (hY : ContDiffAt ℝ 2 Y (0,r)) (hZ : ContDiffAt ℝ 2 Z (0,r))
    (hTrace : (fun w : Space3 => Y (0,w)) =ᶠ[𝓝 r] fun w => Z (0,w))
    (hNormal : (fun w : Space3 => fderiv ℝ Y (0,w) (1,0)) =ᶠ[𝓝 r]
      fun w => fderiv ℝ Z (0,w) (1,0))
    (hg : ∀ a b, DifferentiableAt ℝ (fun p => g p a b) (Y (0,r)))
    (hk : ∀ a b, DifferentiableAt ℝ (fun p => k p a b) (Z (0,r)))
    (hValue : g (Y (0,r)) = k (Z (0,r)))
    (hDeriv : ∀ a b, fderiv ℝ (fun p => g p a b) (Y (0,r)) =
      fderiv ℝ (fun p => k p a b) (Z (0,r)))
    (hφ : DifferentiableAt ℝ φ (Y (0,r))) (hψ : DifferentiableAt ℝ ψ (Z (0,r)))
    (hφv : φ (Y (0,r)) = ψ (Z (0,r)))
    (hφd : fderiv ℝ φ (Y (0,r)) = fderiv ℝ ψ (Z (0,r))) :
    pullMetric Y g (0,r) = pullMetric Z k (0,r) ∧
      (φ ∘ Y) (0,r) = (ψ ∘ Z) (0,r) ∧
      fderiv ℝ (φ ∘ Y) (0,r) = fderiv ℝ (ψ ∘ Z) (0,r) ∧
      ∀ i j : Axis, matrixD (pullMetric Y g) 0 (0,r) i.succ j.succ =
        matrixD (pullMetric Z k) 0 (0,r) i.succ j.succ := by
  have hY₁ := hY.differentiableAt (by norm_num)
  have hZ₁ := hZ.differentiableAt (by norm_num)
  have hD := fderiv_invCharts_eq hY₁ hZ₁ hTrace hNormal.eq_of_nhds
  refine ⟨?_,hφv,?_,fun i j => ?_⟩
  · simp only [pullMetric, jacobian, hD, hValue]
  · rw [(hφ.hasFDerivAt.comp _ hY₁.hasFDerivAt).fderiv,
      (hψ.hasFDerivAt.comp _ hZ₁.hasFDerivAt).fderiv, hD, hφd]
  · have hy := pullMetric_spatial_time_jet hY hg i j
    have hz := pullMetric_spatial_time_jet hZ hk i j
    simp only [hD, hNormal.fderiv_eq, hDeriv, hValue] at hy
    have harg (F : Function4) (hF : DifferentiableAt ℝ F (0,r)) :
        deriv (fun t : ℝ => F (t,r)) 0 = d4 F 0 (0,r) := by
      have ht : HasDerivAt (fun t : ℝ => (t,r)) ((1,0) : Four) 0 :=
        (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 r)
      exact (hF.hasFDerivAt.comp_hasDerivAt 0 ht).deriv
    simp only [matrixD_apply, ← harg _ (pullMetric_differentiableAt_entry hY hg _ _),
      ← harg _ (pullMetric_differentiableAt_entry hZ hk _ _)]
    exact hy.deriv.trans hz.deriv.symm

end QG.Scalar.Geometry
