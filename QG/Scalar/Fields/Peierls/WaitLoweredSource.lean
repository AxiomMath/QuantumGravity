import QG.Scalar.Fields.Peierls.WaitActualLinearBianchi

/-! Lowering the differential Ward identity for a complete source. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.ADM (connection_local contDiffAt_metric_iff)
open QG.Scalar.Geometry.Gauge (gamma gamma_apply matrixD matrixD_apply)

def loweredSourceTensor (g J : Metric4) (p : Four) : Tensor := g p * J p * g p

def covariantTensorDerivativeMatrix (g J : Metric4) (i : Index) (p : Four) : Tensor :=
  matrixD J i p - ((gamma g i p)ᵀ * J p + J p * gamma g i p)

def raisedTensorDerivativeMatrix (g J : Metric4) (i : Index) (p : Four) : Tensor :=
  matrixD J i p + (gamma g i p * J p + J p * (gamma g i p)ᵀ)

theorem covariantTensorDerivativeMatrix_entry (g J : Metric4) (i j k : Index) (p : Four) :
    covariantTensorDerivativeMatrix g J i p j k = covariantTensorDerivative g J i j k p := by
  simp only [covariantTensorDerivativeMatrix, covariantTensorDerivative, Matrix.sub_apply,
    Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, matrixD_apply, gamma_apply,
    ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

theorem loweredTensorDerivative {g J : Metric4} {p : Four}
    (hg : ContDiffAt ℝ 1 g p) (hJ : ContDiffAt ℝ 1 J p)
    (hgs : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (hu : IsUnit (g p).det) (i : Index) :
    covariantTensorDerivativeMatrix g (loweredSourceTensor g J) i p =
      g p * raisedTensorDerivativeMatrix g J i p * g p := by
  have hc := (connection_local hgs hu).1 i
  unfold covariantTensorDerivativeMatrix loweredSourceTensor raisedTensorDerivativeMatrix
  rw [matrixD_mul_at (hg.mul hJ) hg, matrixD_mul_at hg hJ, hc]
  noncomm_ring

/-- The complete-source identity with the free covariant index lowered. -/
theorem completeSource_lowered_divergence {g : Metric4} {φ : Function4} {I : Set ℝ} {J : Source}
    (hJ : CompleteSource g φ I J) {p : Four} (hp : p.1 ∈ I) (hg : ContDiffAt ℝ 1 g p)
    (hgs : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (hu : IsUnit (g p).det) (k : Index) :
    (∑ b, ∑ j, (g p)⁻¹ b j * covariantTensorDerivative g (loweredSourceTensor g J.1) j b k p) =
      J.2 p / 2 * d4 φ k p := by
  let G := (g p)⁻¹
  let D (i : Index) := raisedTensorDerivativeMatrix g J.1 i p
  have hG : G.IsSymm := by
    change ((g p)⁻¹)ᵀ = (g p)⁻¹
    rw [Matrix.transpose_nonsing_inv, hgs.self_of_nhds.eq]
  have hD (j : Index) :
      (∑ b, G b j * covariantTensorDerivative g (loweredSourceTensor g J.1) j b k p) =
        ∑ a, D j j a * g p a k := by
    simp only [← covariantTensorDerivativeMatrix_entry, loweredTensorDerivative hg
      ((hJ.1.2.1 1).contDiffAt) hgs hu]
    change (∑ b, G b j * (g p * D j * g p) b k) = _
    conv_lhs =>
      enter [2, b]
      rw [hG.apply j b]
    change (G * (g p * D j * g p)) j k = _
    rw [← Matrix.mul_assoc G (g p * D j) (g p), ← Matrix.mul_assoc G (g p) (D j),
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, Matrix.mul_apply]
  have hward (a : Index) : 2 * (∑ j, D j j a) =
      J.2 p * ∑ b, G a b * d4 φ b p := by
    have h := hJ.2.2.2.2 p hp a
    unfold D raisedTensorDerivativeMatrix
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, matrixD_apply,
      gamma_apply, ← Finset.sum_add_distrib]
    convert h using 3 with j
    congr 1
    exact Finset.sum_congr rfl fun b _ => by rw [mul_comm (J.1 p j b)]
  have hdual (b : Index) : (∑ a, G a b * g p a k) = if b = k then 1 else 0 := by
    have he := congrArg (fun M : Tensor => M b k) (Matrix.nonsing_inv_mul (g p) hu)
    simp only [Matrix.mul_apply, Matrix.one_apply] at he
    exact (Finset.sum_congr rfl fun a _ => by rw [hG.apply b a]).trans he
  calc
    _ = ∑ j, ∑ a, D j j a * g p a k := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => hD j
    _ = ∑ a, (∑ j, D j j a) * g p a k := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = J.2 p / 2 * (∑ b, (∑ a, G a b * g p a k) * d4 φ b p) := by
      have hwe (a : Index) : (∑ j, D j j a) = J.2 p / 2 * ∑ b, G a b * d4 φ b p := by
        linear_combination hward a / 2
      simp only [hwe, Finset.mul_sum, Finset.sum_mul]
      exact (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring).trans
        Finset.sum_comm
    _ = _ := by simp [hdual]

end QG.Scalar.Fields
