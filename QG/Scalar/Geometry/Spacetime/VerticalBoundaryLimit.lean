import QG.Scalar.Geometry.Spacetime.IsometryConnection
import Mathlib.Topology.Sequences

/-! Nondegenerate subsequential limits of the transported Jacobians. -/

noncomputable section
open Filter Set Matrix Metric
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment Gauge

private theorem metricPair_unit (g : Tensor) (i j : Index) :
    metricPair g (unit4 i) (unit4 j) = g i j := by
  have hu (a b : Index) : coordinate a (unit4 b) = if a = b then 1 else 0 := by
    simpa only [matrixOf_apply, ContinuousLinearMap.id_apply, Matrix.one_apply, coordinate_apply]
      using congrFun (congrFun matrixOf_id a) b
  simp [metricPair, ← coordinate_apply, hu, mul_ite]

/-- Every bounded sequence of Jacobians of a comparison, evaluated at paired
points converging inside the solved strips, has an invertible subsequential
limit that preserves the limiting metrics. -/
theorem Identification.exists_jacobian_limit_of_bound {c : Constants} {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} (F : Identification A B σ)
    (hA : SolvedWait c A) (hB : SolvedWait c B)
    {p : ℕ → Four} {u v : Four} (hp : ∀ n, p n ∈ F.source)
    (hu : Tendsto p atTop (𝓝 u)) (hv : Tendsto (F.toFun ∘ p) atTop (𝓝 v))
    (huT : u.1 ∈ A.times) (hvT : v.1 ∈ B.times)
    {R : ℝ} (hR : ∀ᶠ n in atTop, ‖jacobian F.toFun (p n)‖ ≤ R) :
    ∃ J : Tensor, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => jacobian F.toFun (p (φ n))) atTop (𝓝 J) ∧
      Jᵀ * B.metric v * J = A.metric u ∧ IsUnit J.det := by
  let f : ℕ → Tensor := fun n => jacobian F.toFun (p n)
  have hf : ∀ᶠ n in atTop, f n ∈ closedBall (0 : Tensor) R := by
    simpa only [mem_closedBall, dist_zero_right] using hR
  obtain ⟨J,_,φ,hφ,hJ⟩ := (isCompact_closedBall (0 : Tensor) R).tendsto_subseq' hf.frequently
  have hcont {D : Wait} (hD : SolvedWait c D) {q : Four} (hq : q.1 ∈ D.times) :
      ContinuousAt D.metric q := by
    have hN := (hD.times_open.prod (isOpen_univ : IsOpen (univ : Set Space3))).mem_nhds
      (show q ∈ D.times ×ˢ univ from ⟨hq,mem_univ _⟩)
    exact (ADM.contDiffAt_metric_iff.mpr (fun i j =>
      (hD.metric_smooth i j).contDiffAt hN)).continuousAt
  have hAu := (hcont hA huT).tendsto.comp (hu.comp hφ.tendsto_atTop)
  have hBv := (hcont hB hvT).tendsto.comp (hv.comp hφ.tendsto_atTop)
  have hJT : Tendsto (fun n => (f (φ n))ᵀ) atTop (𝓝 Jᵀ) :=
    continuous_id.matrix_transpose.continuousAt.tendsto.comp hJ
  have hPull : Tendsto (fun n => (f (φ n))ᵀ * B.metric (F.toFun (p (φ n))) * f (φ n))
      atTop (𝓝 (Jᵀ * B.metric v * J)) := (hJT.mul hBv).mul hJ
  have he (n : ℕ) :
      (f (φ n))ᵀ * B.metric (F.toFun (p (φ n))) * f (φ n) = A.metric (p (φ n)) := by
    change pullMetric F.toFun B.metric (p (φ n)) = _
    rw [pullMetric_eq]
    ext i j
    simpa only [Matrix.of_apply, metricPair_unit] using
      (F.isometry _ (hp (φ n)) (unit4 i) (unit4 j)).symm
  have hEq := tendsto_nhds_unique_of_forall hPull hAu he
  refine ⟨J,φ,hφ,hJ,hEq,isUnit_iff_ne_zero.mpr fun hzero => ?_⟩
  have hdet := congrArg Matrix.det hEq
  simp only [det_mul, det_transpose, hzero, zero_mul] at hdet
  exact (hA.margins u huT).2.2.ne hdet.symm

end QG.Scalar.Geometry
