import QG.Scalar.Scattering.Trees.Vertices.TreeLorentzAction

/-! Invariance of the volume coefficients under a constant Lorentz frame. -/

noncomputable section
open scoped Matrix ContDiff Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [DecidableEq ι] [Fintype ι]

private def metricSeries (g : JetTensor ι ℂ) (t : ι → ℝ) : CTensor :=
  ∑ B : Finset ι, (∏ i ∈ B, t i) • g B

omit [DecidableEq ι] in
private theorem smooth_metricSeries (g : JetTensor ι ℂ) :
    ContDiffAt ℝ ∞ (metricSeries g) 0 := by
  refine ContDiffAt.sum fun B _ => ?_
  exact (contDiffAt_prod fun i _ => contDiffAt_pi.mp contDiffAt_id i).smul contDiffAt_const

private theorem metricSeries_coeff (g : JetTensor ι ℂ) (B : Finset ι) (i j : Index) :
    coefficient B (fun t => metricSeries g t i j) = g B i j := by
  have hdiff (C : Finset ι) : ContDiffAt ℝ ∞ (fun t : ι → ℝ => (∏ i ∈ C, t i) • g C i j) 0 :=
    (contDiffAt_prod fun i _ => contDiffAt_pi.mp contDiffAt_id i).smul contDiffAt_const
  simp only [metricSeries, Matrix.sum_apply, Matrix.smul_apply]
  rw [coefficient_sum B Finset.univ _ (fun C _ => hdiff C)]
  simp only [coefficient_monomial, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem metricSeries_det (g : JetTensor ι ℂ) (A : Finset ι) :
    coefficient A (fun t => (metricSeries g t).det) = metricDeterminantJet g A := by
  rw [coefficient_det A (smooth_metricSeries g)]
  simp only [metricSeries_coeff, metricDeterminantJet]

omit [DecidableEq ι] in
private theorem metricSeries_transport (Q : CTensor) (g : JetTensor ι ℂ) (t : ι → ℝ) :
    metricSeries (pullJet Q g) t = Qᵀ * metricSeries g t * Q := by
  simp only [metricSeries, pullJet, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq ι] [Fintype ι] in
theorem detFrame_square (Q : CTensor) (hQ : Qᵀ * metricEta * Q = metricEta) :
    Q.det * Q.det = 1 := by
  have h := congrArg Matrix.det hQ
  change (Qᵀ * eta * Q).det = eta.det at h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_eta] at h
  linear_combination -h

theorem metricDeterminantJet_transport (Q : CTensor) (hQ : Qᵀ * metricEta * Q = metricEta)
    (g : JetTensor ι ℂ) : metricDeterminantJet (pullJet Q g) = metricDeterminantJet g := by
  have h (t : ι → ℝ) : (metricSeries (pullJet Q g) t).det = (metricSeries g t).det := by
    rw [metricSeries_transport, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      mul_right_comm, detFrame_square Q hQ, one_mul]
  funext A
  rw [← metricSeries_det, ← metricSeries_det, funext h]

theorem volumeFactorJet_transport (Q : CTensor) (hQ : Qᵀ * metricEta * Q = metricEta)
    (half : ℂ) (g : JetTensor ι ℂ) :
    volumeFactorJetWithHalf half (metricDeterminantJet (pullJet Q g)) =
      volumeFactorJetWithHalf half (metricDeterminantJet g) := by
  rw [metricDeterminantJet_transport Q hQ]

end QG.Scalar.Scattering
