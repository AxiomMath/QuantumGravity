import QG.Scalar.Scattering.Products.FieldGroupUniform
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Differentiation of a finite Bose product. The exponential loss in
the two count bounds is paid by the radius of the window series. -/

noncomputable section
open scoped TensorProduct
namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {H : Hilbert} (S : Sectors H) (r s : ℕ)

/-- Curried version of the finite join on pure tensors. -/
def fieldMultiply : H.E →L[ℂ] H.E →L[ℂ] H.E :=
  (ContinuousLinearMap.compL ℂ H.E (H.E ⊗[ℂ] H.E) H.E
    ((fieldJoin S r s).comp UniformSpace.Completion.toComplL)).comp
      (TensorProduct.mkL ℂ H.E H.E)

theorem fieldMultiply_apply (u v : H.E) :
    fieldMultiply S r s u v = fieldJoin S r s (orderedPure u v) := rfl

theorem fieldMultiply_deriv {u v : ℝ → H.E} {u' v' : H.E} {a : ℝ}
    (hu : HasDerivAt u u' a) (hv : HasDerivAt v v' a) :
    HasDerivAt (fun z => fieldMultiply S r s (u z) (v z))
      (fieldMultiply S r s u' (v a) + fieldMultiply S r s (u a) v') a :=
  (((fieldMultiply S r s).bilinearRestrictScalars ℝ).hasFDerivAt.comp_hasDerivAt a hu).clm_apply hv

private theorem fieldJoin_term_bound {i j : ℕ} (hi : i ≤ r) (hj : j ≤ s) :
    ‖(orderedSplit S i j).adjoint‖ ≤ (2 : ℝ)^(r+s) := by
  have he : ((i+j).choose i : ℝ) ≤ (2 : ℝ)^(r+s) := by
    exact_mod_cast (Nat.choose_le_two_pow (i+j) i).trans
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add hi hj))
  rw [LinearIsometryEquiv.norm_map]
  exact (orderedSplit_norm_le S i j).trans ((Real.sqrt_le_sqrt he).trans
    (Real.sqrt_le_self_iff.mpr (Or.inr (one_le_pow₀ (by norm_num)))))

theorem fieldJoin_norm : ‖fieldJoin S r s‖ ≤ (4 : ℝ)^(r+s) := by
  have hlen (n : ℕ) : ((n+1 : ℕ) : ℝ) ≤ (2 : ℝ)^n := by
    exact_mod_cast (show n+1 ≤ 2^n by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_le_two_pow n 1)
  unfold fieldJoin
  refine (norm_sum_le (Finset.range (r+1))
    (fun i => ∑ j ∈ Finset.range (s+1), (orderedSplit S i j).adjoint)).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range (r+1), ∑ _ ∈ Finset.range (s+1), (2 : ℝ)^(r+s) := by
      refine Finset.sum_le_sum fun i hi =>
        (norm_sum_le (Finset.range (s+1)) (fun j => (orderedSplit S i j).adjoint)).trans
          (Finset.sum_le_sum fun j hj => ?_)
      exact fieldJoin_term_bound S r s (Finset.mem_range_succ_iff.mp hi)
        (Finset.mem_range_succ_iff.mp hj)
    _ = ((r+1 : ℕ) : ℝ)*((s+1 : ℕ) : ℝ)*2^(r+s) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_assoc]
    _ ≤ ((2 : ℝ)^r*2^s)*2^(r+s) := mul_le_mul_of_nonneg_right
      (mul_le_mul (hlen r) (hlen s) (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = 4^(r+s) := by rw [← pow_add, ← mul_pow]; norm_num

theorem fieldMultiply_bound (u v : H.E) :
    ‖fieldMultiply S r s u v‖ ≤ (4 : ℝ)^(r+s) * (‖u‖ * ‖v‖) := by
  rw [fieldMultiply_apply, ← orderedPure_norm]
  exact (fieldJoin S r s).le_of_opNorm_le (fieldJoin_norm S r s) _

end QG.Scalar.Scattering
