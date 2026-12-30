import QG.Scalar.Fields.Peierls.WaitCovectorWave
import QG.Scalar.Fields.Slices.WaitSourceTrace

/-! Divergence of the symmetrized gauge gradient. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open QG.Scalar.Geometry.Gauge (gamma gamma_apply matrixD matrixD_apply)

def symCovectorDerivative (g U : Metric4) (l : Index) (p : Four) : Tensor :=
  Matrix.of fun i j => (covectorMatrixDerivative (gamma g) U i p j l +
    covectorMatrixDerivative (gamma g) U j p i l) / 2

theorem covariantTensorDerivative_symCovectorDerivative {g U : Metric4} {p : Four}
    (hC : ∀ i, ContDiffAt ℝ 1 (gamma g i) p) (hU : ContDiffAt ℝ 2 U p)
    (i j k l : Index) :
    covariantTensorDerivative g (symCovectorDerivative g U l) i j k p =
      (covectorMatrixHessian (gamma g) U i j p k l +
        covectorMatrixHessian (gamma g) U i k p j l) / 2 := by
  let A := covectorMatrixDerivative (gamma g) U
  have hA (i : Index) : ContDiffAt ℝ 1 (A i) p := by
    have ht : ContDiffAt ℝ 1 (fun q => (gamma g i q)ᵀ) p :=
      contDiffAt_metric_iff.mpr fun a b => contDiffAt_metric_iff.mp (hC i) b a
    exact (matrixD_smooth_at hU i).sub (ht.mul (hU.of_le (by norm_num)))
  have hf (i j : Index) : DifferentiableAt ℝ (fun q => A i q j l) p :=
    ((contDiffAt_metric_iff.mp (hA i)) j l).differentiableAt one_ne_zero
  have hder : d4 (fun q => (A j q k l + A k q j l) / 2) i p =
      (d4 (fun q => A j q k l) i p + d4 (fun q => A k q j l) i p) / 2 := by
    have h := (((hf j k).hasFDerivAt).add ((hf k j).hasFDerivAt)).mul_const (2⁻¹ : ℝ)
    have he := congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i)) h.fderiv
    change (fderiv ℝ (fun q => (A j q k l + A k q j l) * 2⁻¹) p) (unit4 i) = _ at he
    simpa only [d4, div_eq_mul_inv, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul, mul_comm] using he
  have hH (j k : Index) : covectorMatrixHessian (gamma g) U i j p k l =
      d4 (fun q => A j q k l) i p -
        (∑ a, connection g p a i k * A j p a l) - (∑ a, connection g p a i j * A a p k l) := by
    change (matrixD (A j) i p - (gamma g i p)ᵀ * A j p -
      ∑ a, gamma g i p a j • A a p) k l = _
    simp only [Matrix.sub_apply, matrixD_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, gamma_apply]
  change d4 (fun q => (A j q k l + A k q j l) / 2) i p -
    ∑ a, (connection g p a i j * ((A a p k l + A k p a l) / 2) +
      connection g p a i k * ((A j p a l + A a p j l) / 2)) = _
  rw [hder, hH, hH]
  simp only [← mul_div_assoc, mul_add, Finset.sum_add_distrib, ← Finset.sum_div]
  ring

/-- Twice the divergence of the trace reversal of the symmetrized gauge gradient. -/
theorem symCovectorDerivative_traceDivergence {g U : Metric4} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hs : ∀ q ∈ S, (g q).IsSymm) (hu : ∀ q ∈ S, IsUnit (g q).det)
    {p : Four} (hp : p ∈ S) (hU : ContDiffAt ℝ 2 U p) (k l : Index) :
    let T := symCovectorDerivative g U l
    2 * (∑ b, ∑ j, (g p)⁻¹ b j * (covariantTensorDerivative g T j b k p -
      covariantTensorDerivative g T k b j p / 2)) =
      (∑ b, ∑ j, (g p)⁻¹ b j * covectorMatrixHessian (gamma g) U j b p k l) +
        ∑ a, (∑ b, (g p)⁻¹ a b * ricci g p b k) * U p a l := by
  intro T
  let H (i j : Index) := covectorMatrixHessian (gamma g) U i j p
  let G := (g p)⁻¹
  have hG : G.IsSymm := by
    change ((g p)⁻¹)ᵀ = (g p)⁻¹
    rw [Matrix.transpose_nonsing_inv, (hs p hp).eq]
  obtain ⟨_, hΓ, _, _, _⟩ := open_metric_connection hS hg hs hu hp
  have hD (i j k : Index) :
      covariantTensorDerivative g T i j k p = (H i j k l + H i k j l) / 2 :=
    covariantTensorDerivative_symCovectorDerivative (fun i => (hΓ i).of_le (by norm_num))
      hU i j k l
  have hswap : (∑ b, ∑ j, G b j * H k j b l) = ∑ b, ∑ j, G b j * H k b j l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by rw [hG.apply b j]
  have htrace := covectorHessian_traceReverse_of_open_metric hS hg hs hu hp hU k l
  change (∑ b, ∑ j, G b j * (H j b k l + H j k b l - H k b j l)) = _ at htrace
  rw [← htrace]
  simp only [hD]
  change 2 * (∑ b, ∑ j, G b j * ((H j b k l + H j k b l) / 2 -
    ((H k b j l + H k j b l) / 2) / 2)) = _
  simp only [mul_sub, ← mul_div_assoc, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_div, hswap]
  ring

end QG.Scalar.Fields
