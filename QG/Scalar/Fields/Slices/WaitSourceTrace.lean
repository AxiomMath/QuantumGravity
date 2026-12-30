import QG.Scalar.Fields.Peierls.WaitLoweredSource

/-! Trace reversal of complete sources in four spacetime dimensions. -/

noncomputable section

open Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.ADM (connection_local contDiffAt_metric_iff matrixD_inv traceAdjust)
open QG.Scalar.Geometry.Gauge (d4_mul d4_sum gamma matrixD matrixD_apply)

private theorem trace_mul_of_symmetric {G : Tensor} (hG : G.IsSymm) (A : Tensor) :
    (G * A).trace = contract G A := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, contract]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hG.apply i j]

private theorem matrix_inv_contDiffAt_one {g : Metric4} {p : Four} (hg : ContDiffAt ℝ 1 g p)
    (hu : IsUnit (g p).det) : ContDiffAt ℝ 1 (fun q => (g q)⁻¹) p := by
  obtain ⟨u, h⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hu
  have hi := contDiffAt_ringInverse (𝕜 := ℝ) (n := 1) u
  rw [h] at hi
  simpa only [Matrix.nonsing_inv_eq_ringInverse] using hi.fun_comp p hg

private theorem matrixD_smul_at {f : Function4} {A : Metric4} {p : Four}
    (hf : DifferentiableAt ℝ f p) (hA : ContDiffAt ℝ 1 A p) (i : Index) :
    matrixD (fun q => f q • A q) i p = d4 f i p • A p + f p • matrixD A i p := by
  ext a b
  simpa only [matrixD_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
    d4_mul hf (((contDiffAt_metric_iff.mp hA) a b).differentiableAt one_ne_zero) i

private theorem inverseMatrixD_of_compatibility {g : Metric4} {p : Four}
    (hg : ContDiffAt ℝ 1 g p) (hu : IsUnit (g p).det)
    (hc : ∀ i, matrixD g i p = (gamma g i p)ᵀ * g p + g p * gamma g i p) (i : Index) :
    matrixD (fun q => (g q)⁻¹) i p = -((g p)⁻¹ * (gamma g i p)ᵀ + gamma g i p * (g p)⁻¹) := by
  rw [matrixD_inv (hg.differentiableAt one_ne_zero) hu, hc]
  congr 1
  let G := g p
  let K := gamma g i p
  change G⁻¹ * (Kᵀ * G + G * K) * G⁻¹ = G⁻¹ * Kᵀ + K * G⁻¹
  calc
    _ = (G⁻¹ * Kᵀ) * (G * G⁻¹) + (G⁻¹ * G) * (K * G⁻¹) := by noncomm_ring
    _ = _ := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu, mul_one, one_mul]

private theorem trace_function_derivative {A : Metric4} {p : Four}
    (hA : ContDiffAt ℝ 1 A p) (i : Index) :
    d4 (fun q => (A q).trace) i p = (matrixD A i p).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, matrixD_apply]
  exact d4_sum Finset.univ (fun a _ =>
    ((contDiffAt_metric_iff.mp hA) a a).differentiableAt one_ne_zero) i

theorem metricTraceDerivative {g T : Metric4} {p : Four}
    (hg : ContDiffAt ℝ 1 g p) (hT : ContDiffAt ℝ 1 T p) (hu : IsUnit (g p).det)
    (hgs : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (i : Index) :
    d4 (fun q => contract (g q)⁻¹ (T q)) i p =
      contract (g p)⁻¹ (covariantTensorDerivativeMatrix g T i p) := by
  let G (q : Four) := (g q)⁻¹
  let K := gamma g i p
  have hG₁ : ContDiffAt ℝ 1 G p := matrix_inv_contDiffAt_one hg hu
  have hGs : ∀ᶠ q in 𝓝 p, (G q).IsSymm := by
    filter_upwards [hgs] with q hq
    change ((g q)⁻¹)ᵀ = (g q)⁻¹
    rw [Matrix.transpose_nonsing_inv, hq.eq]
  have hTr : (fun q => contract (G q) (T q)) =ᶠ[𝓝 p] fun q => (G q * T q).trace := by
    filter_upwards [hGs] with q hq using (trace_mul_of_symmetric hq (T q)).symm
  change d4 (fun q => contract (G q) (T q)) i p = _
  rw [show d4 (fun q => contract (G q) (T q)) i p = d4 (fun q => (G q * T q).trace) i p from
    congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i)) hTr.fderiv_eq,
    trace_function_derivative (hG₁.mul hT), matrixD_mul_at hG₁ hT,
    show matrixD G i p = -(G p * Kᵀ + K * G p) from
      inverseMatrixD_of_compatibility hg hu (connection_local hgs hu).1 i,
    ← trace_mul_of_symmetric hGs.self_of_nhds]
  change ((-(G p * Kᵀ + K * G p)) * T p + G p * matrixD T i p).trace =
      (G p * (matrixD T i p - (Kᵀ * T p + T p * K))).trace
  have he : (K * (G p * T p)).trace = (G p * (T p * K)).trace := by
    rw [Matrix.trace_mul_comm K, Matrix.mul_assoc]
  simp only [neg_mul, add_mul, Matrix.trace_add, Matrix.trace_neg, mul_sub, mul_add,
    Matrix.trace_sub, Matrix.mul_assoc]
  rw [he]
  ring

theorem traceAdjust_covariantTensorDerivative {g T : Metric4} {p : Four}
    (hg : ContDiffAt ℝ 1 g p) (hT : ContDiffAt ℝ 1 T p) (hu : IsUnit (g p).det)
    (hgs : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (i : Index) :
    covariantTensorDerivativeMatrix g (fun q => traceAdjust (g q) (T q)) i p =
      traceAdjust (g p) (covariantTensorDerivativeMatrix g T i p) := by
  let s (q : Four) := contract (g q)⁻¹ (T q) / 2
  let K := gamma g i p
  have hG : ContDiffAt ℝ 1 (fun q => (g q)⁻¹) p := matrix_inv_contDiffAt_one hg hu
  have hs₁ : ContDiffAt ℝ 1 s p := by
    unfold s contract
    exact (ContDiffAt.sum fun b _ => ContDiffAt.sum fun a _ =>
      ((contDiffAt_metric_iff.mp hG) b a).mul ((contDiffAt_metric_iff.mp hT) b a)).div_const 2
  have hs : d4 s i p = contract (g p)⁻¹ (covariantTensorDerivativeMatrix g T i p) / 2 := by
    have h : DifferentiableAt ℝ (fun q => contract (g q)⁻¹ (T q)) p :=
      DifferentiableAt.fun_sum fun b _ => DifferentiableAt.fun_sum fun a _ =>
        (((contDiffAt_metric_iff.mp hG) b a).differentiableAt one_ne_zero).mul
          (((contDiffAt_metric_iff.mp hT) b a).differentiableAt one_ne_zero)
    change d4 (fun q => contract (g q)⁻¹ (T q) / 2) i p = _
    simp [d4, div_eq_mul_inv, fderiv_mul_const h]
    simpa only [div_eq_mul_inv, d4, mul_comm] using
      congrArg (fun z : ℝ => z / 2) (metricTraceDerivative hg hT hu hgs i)
  let D := covariantTensorDerivativeMatrix g T i p
  change matrixD (fun q => T q - s q • g q) i p -
      (Kᵀ * (T p - s p • g p) + (T p - s p • g p) * K) =
    D - (contract (g p)⁻¹ D / 2) • g p
  have hB : ContDiffAt ℝ 1 (fun q => s q • g q) p := hs₁.smul hg
  rw [matrixD_sub_at hT hB, matrixD_smul_at (hs₁.differentiableAt one_ne_zero) hg,
    hs, (connection_local hgs hu).1]
  unfold D covariantTensorDerivativeMatrix
  change _ = matrixD T i p - (Kᵀ * T p + T p * K) -
    (contract (g p)⁻¹ (matrixD T i p - (Kᵀ * T p + T p * K)) / 2) • g p
  simp only [K, smul_add, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  abel

private theorem traceAdjust_gradient_contraction {g : Tensor} (hg : g.IsSymm)
    (hu : IsUnit g.det) (D : Index → Tensor) (k : Index) :
    (∑ b, ∑ j, g⁻¹ b j * (traceAdjust g (D j) b k - traceAdjust g (D k) b j / 2)) =
      ∑ b, ∑ j, g⁻¹ b j * D j b k := by
  let G := g⁻¹
  let s (j : Index) := contract G (D j) / 2
  have hG : G.IsSymm := by
    change (g⁻¹)ᵀ = g⁻¹
    rw [Matrix.transpose_nonsing_inv, hg.eq]
  have htrace : contract G g = 4 := by
    rw [← trace_mul_of_symmetric hG, Matrix.nonsing_inv_mul _ hu]
    simp
  have hprod (j : Index) : (∑ b, G b j * g b k) = if j = k then 1 else 0 := by
    have h := congrArg (fun M : Tensor => M j k) (Matrix.nonsing_inv_mul g hu)
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    exact (Finset.sum_congr rfl fun b _ => by rw [hG.apply j b]).trans h
  have hA : (∑ b, ∑ j, G b j * (s j * g b k)) = s k := by
    rw [Finset.sum_comm]
    have h (j : Index) : (∑ b, G b j * (s j * g b k)) = s j * ∑ b, G b j * g b k := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp only [h, hprod, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hC : (∑ b, ∑ j, G b j * (s k * g b j)) = 4 * s k := by
    calc
      _ = (∑ b, ∑ j, G b j * g b j) * s k := by
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := congrArg (fun u : ℝ => u * s k) htrace
  change (∑ b, ∑ j, G b j * ((D j b k - s j * g b k) - (D k b j - s k * g b j) / 2)) = _
  simp only [sub_div, mul_sub, ← mul_div_assoc, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [hA, hC]
  change (∑ b, ∑ j, G b j * D j b k) - s k -
    (s k - (4 * s k) / 2) = ∑ b, ∑ j, G b j * D j b k
  ring

theorem completeSource_traceAdjust_divergence {g : Metric4} {φ : Function4} {I : Set ℝ} {J : Source}
    (hJ : CompleteSource g φ I J) {p : Four} (hp : p.1 ∈ I) (hg : ContDiffAt ℝ 1 g p)
    (hgs : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (hu : IsUnit (g p).det) (k : Index) :
    let T := fun q => traceAdjust (g q) (loweredSourceTensor g J.1 q)
    (∑ b, ∑ j, (g p)⁻¹ b j * (covariantTensorDerivative g T j b k p -
      covariantTensorDerivative g T k b j p / 2)) = J.2 p / 2 * d4 φ k p := by
  intro T
  let L := loweredSourceTensor g J.1
  have hL : ContDiffAt ℝ 1 L p := (hg.mul ((hJ.1.2.1 1).contDiffAt)).mul hg
  have hD (i b j : Index) :
      covariantTensorDerivative g T i b j p =
        traceAdjust (g p) (covariantTensorDerivativeMatrix g L i p) b j := by
    rw [← covariantTensorDerivativeMatrix_entry]
    exact congrArg (fun M : Tensor => M b j) (traceAdjust_covariantTensorDerivative hg hL hu hgs i)
  simp only [hD]
  rw [traceAdjust_gradient_contraction hgs.self_of_nhds hu]
  simpa only [covariantTensorDerivativeMatrix_entry] using
    completeSource_lowered_divergence hJ hp hg hgs hu k

end QG.Scalar.Fields
