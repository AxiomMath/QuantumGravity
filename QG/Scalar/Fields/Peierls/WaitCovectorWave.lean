import QG.Scalar.Fields.Slices.WaitBianchiBackground

/-! The covector wave identity for the divergence of a trace-reversed gauge gradient. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.Gauge (curvature curvature_apply gamma)

theorem covectorHessian_traceReverse_contraction
    {g U : Metric4} {p : Four}
    (hC : ∀ i, ContDiffAt ℝ 1 (gamma g i) p) (hU : ContDiffAt ℝ 2 U p)
    (ht : ∀ a i j, gamma g i p a j = gamma g j p a i)
    (hG : ((g p)⁻¹).IsSymm)
    (hskew : ∀ j k, curvature (gamma g) j k p * (g p)⁻¹ +
      (g p)⁻¹ * (curvature (gamma g) j k p)ᵀ = 0) (k l : Index) :
    let H := fun i j => covectorMatrixHessian (gamma g) U i j p
    (∑ b, ∑ j, (g p)⁻¹ b j * (H j b k l + H j k b l - H k b j l)) =
      (∑ b, ∑ j, (g p)⁻¹ b j * H j b k l) +
        ∑ a, (∑ b, (g p)⁻¹ a b * ricci g p b k) * U p a l := by
  intro H
  let F := fun i j => curvature (gamma g) i j p
  let G := (g p)⁻¹
  have hGs : G.IsSymm := hG
  have hswap : (∑ b, ∑ j, G b j * H k b j l) = ∑ b, ∑ j, G b j * H k j b l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by rw [hGs.apply j b]
  have hcomm (j b : Index) : H j k b l - H k j b l = -∑ a, F j k a b * U p a l := by
    have hc := congrArg (fun M : Tensor => M b l) (covectorMatrixHessian_comm hC hU ht j k)
    simpa only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply] using hc
  have htrace (r : Index) : (∑ j, F j k j r) = ricci g p r k := by
    change _ = ∑ j, riemann g p j r j k
    exact Finset.sum_congr rfl fun j _ => curvature_apply g j k p j r
  have hpoint (a j : Index) :
      (∑ b, G b j * F j k a b) = -(∑ b, G a b * F j k j b) := by
    have h := congrArg (fun M : Tensor => M a j) (hskew j k)
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
    simp only [mul_comm] at h ⊢
    exact eq_neg_of_add_eq_zero_left h
  have hRic (a : Index) : (∑ b, ∑ j, G b j * F j k a b) =
      -(∑ b, G a b * ricci g p b k) := by
    rw [Finset.sum_comm]
    calc
      (∑ j, ∑ b, G b j * F j k a b) = -(∑ j, ∑ b, G a b * F j k j b) := by
        simp only [hpoint, Finset.sum_neg_distrib]
      _ = _ := by
        rw [show (∑ j, ∑ b, G a b * F j k j b) = ∑ b, ∑ j, G a b * F j k j b
          from Finset.sum_comm]
        simp only [← Finset.mul_sum, htrace]
  have hD : (∑ b, ∑ j, G b j * H j k b l) - (∑ b, ∑ j, G b j * H k j b l) =
      ∑ a, (∑ b, G a b * ricci g p b k) * U p a l := by
    simp only [← Finset.sum_sub_distrib, ← mul_sub, hcomm, mul_neg,
      Finset.sum_neg_distrib]
    calc
      -(∑ b, ∑ j, G b j * ∑ a, F j k a b * U p a l) =
          -(∑ a, (∑ b, ∑ j, G b j * F j k a b) * U p a l) := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
        congr 1
        calc
          _ = ∑ b, ∑ a, ∑ j, G b j * F j k a b * U p a l :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      _ = _ := by simp only [hRic, neg_mul, Finset.sum_neg_distrib, neg_neg]
  change (∑ b, ∑ j, G b j * (H j b k l + H j k b l - H k b j l)) =
    (∑ b, ∑ j, G b j * H j b k l) + ∑ a, (∑ b, G a b * ricci g p b k) * U p a l
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hswap]
  linarith

theorem covectorHessian_traceReverse_of_open_metric {g U : Metric4} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hs : ∀ q ∈ S, (g q).IsSymm) (hu : ∀ q ∈ S, IsUnit (g q).det)
    {p : Four} (hp : p ∈ S) (hU : ContDiffAt ℝ 2 U p) (k l : Index) :
    let H := fun i j => covectorMatrixHessian (gamma g) U i j p
    (∑ b, ∑ j, (g p)⁻¹ b j * (H j b k l + H j k b l - H k b j l)) =
      (∑ b, ∑ j, (g p)⁻¹ b j * H j b k l) +
        ∑ a, (∑ b, (g p)⁻¹ a b * ricci g p b k) * U p a l := by
  obtain ⟨_, hΓ, ht, _, hskew⟩ := open_metric_connection hS hg hs hu hp
  have hinv : ((g p)⁻¹).IsSymm := by
    change ((g p)⁻¹)ᵀ = (g p)⁻¹
    rw [Matrix.transpose_nonsing_inv, (hs p hp).eq]
  exact covectorHessian_traceReverse_contraction (fun i => (hΓ i).of_le (by norm_num))
    hU ht hinv (fun j k => metric_skew_inverse (hu p hp) (hskew j k).eq_of_nhds) k l

end QG.Scalar.Fields
