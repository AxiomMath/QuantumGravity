import QG.Scalar.Scattering.Trees.Vertices.CoeffLinear
import QG.Scalar.Scattering.Trees.Vertices.CoeffProduct
import QG.Scalar.Scattering.Trees.Vertices.CoeffMonomial
import QG.Scalar.Scattering.Trees.Vertices.ActionSmooth

/-! Product and inverse recursions for square-free matrix coefficients. -/

noncomputable section
open Filter
open scoped Matrix.Norms.Frobenius ContDiff Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem coefficient_matrix_mul (A : Finset ι) {g h : (ι → ℝ) → CTensor}
    (hg : ContDiffAt ℝ ∞ g 0) (hh : ContDiffAt ℝ ∞ h 0) :
    coefficient A (fun t => g t * h t) =
      ∑ B ∈ A.powerset, coefficient B g * coefficient (A \ B) h := by
  have entry_coefficient (B : Finset ι) {f : (ι → ℝ) → CTensor}
      (hf : ContDiffAt ℝ ∞ f 0) (i j : Index) :
      (coefficient B f) i j = coefficient B (fun t => f t i j) :=
    (coefficient_clm (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap B hf).symm
  refine Matrix.ext fun i j => ?_
  rw [entry_coefficient A (hg.mul hh), Matrix.sum_apply]
  simp only [Matrix.mul_apply]
  rw [coefficient_sum A Finset.univ (fun k t => g t i k * h t k j)
    (fun k _ => (smooth_matrix_entry hg i k).mul (smooth_matrix_entry hh k j))]
  simp only [coefficient_mul A (smooth_matrix_entry hg i _) (smooth_matrix_entry hh _ j),
    entry_coefficient _ hg, entry_coefficient _ hh]
  exact Finset.sum_comm

private theorem eta_mul_eta : eta * eta = 1 := by
  rw [eta, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  split <;> simp

theorem eta_inv : eta⁻¹ = eta := by
  have hd : IsUnit eta.det := isUnit_iff_ne_zero.mpr (by rw [det_eta]; norm_num)
  calc
    eta⁻¹ = eta⁻¹ * (eta * eta) := by rw [eta_mul_eta, mul_one]
    _ = eta := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ hd, one_mul]

theorem coefficient_matrix_inv (A : Finset ι) (hA : A.Nonempty)
    {g : (ι → ℝ) → CTensor} (hg : ContDiffAt ℝ ∞ g 0) (h0 : g 0 = eta) :
    coefficient A (fun t => (g t)⁻¹) =
      -(∑ B ∈ A.powerset.erase A,
        coefficient B (fun t => (g t)⁻¹) * coefficient (A \ B) g) * eta := by
  have hd : (g 0).det ≠ 0 := by rw [h0, det_eta]; norm_num
  have hinv := smooth_matrix_inv hg hd
  have hdet : ∀ᶠ t in 𝓝 0, (g t).det ≠ 0 :=
    (smooth_matrix_det hg).continuousAt.tendsto.eventually (eventually_ne_nhds hd)
  have hprod : (fun t => (g t)⁻¹ * g t) =ᶠ[𝓝 0] fun _ => (1 : CTensor) :=
    hdet.mono fun t ht => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht)
  have hsum : (∑ B ∈ A.powerset,
        coefficient B (fun t => (g t)⁻¹) * coefficient (A \ B) g) = 0 := by
    rw [← coefficient_matrix_mul A hinv hg, coefficient_congr A hprod,
      coefficient_const, ite_eq_right hA.ne_empty]
  have herase := Finset.sum_erase_add
    (s := A.powerset) (f := fun B => coefficient B (fun t => (g t)⁻¹) * coefficient (A \ B) g)
    (Finset.mem_powerset.mpr le_rfl)
  rw [hsum, Finset.sdiff_self, coefficient_empty, h0] at herase
  have hcoeff := eq_neg_of_add_eq_zero_right herase
  simpa only [mul_assoc, eta_mul_eta, mul_one] using congrArg (fun T : CTensor => T * eta) hcoeff

end QG.Scalar.Scattering
