import QG.Scalar.Integration.SlowRows.RegisteredSlowMiddlePrice
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle

/-! The bounded middle operator of the occupied creation row. -/

noncomputable section

open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Oscillator
open private countMiddleOccupations mem_countMiddleOccupations countMiddleEmbedding
  countMiddleEmbedding_adjoint countMiddle_bessel
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle

set_option autoImplicit false

variable {H : Hilbert} {d : ℕ}

private def slowMiddleOccupations (M : ℕ) : Finset (Occupation d) :=
  (countMiddleOccupations M).filter (fun a => level a + 1 ≤ M)

private theorem mem_slowMiddleOccupations (M : ℕ) (a : Occupation d) :
    a ∈ slowMiddleOccupations M ↔ level a + 1 ≤ M := by
  rw [slowMiddleOccupations, Finset.mem_filter, mem_countMiddleOccupations]
  exact ⟨And.right, fun h => ⟨by omega, h⟩⟩

/-- The finite occupation cap controls the input after the removal. The
complementary carrier passes through unchanged. -/
def slowMiddle (T : Columns H (Occupation d)) (k M : ℕ) (q j l : Fin d) : Op H :=
  ∑ a ∈ slowMiddleOccupations M,
    (slowMiddleWeight k M q j l a : ℂ) •
      (countMiddleEmbedding T (a + step q + step l + step j)).comp
        (countMiddleEmbedding T a).adjoint

theorem slowMiddle_apply (T : Columns H (Occupation d)) (k M : ℕ) (q j l : Fin d)
    (a : Occupation d) (w : T.rem.E) :
    slowMiddle T k M q j l (T.V a w) =
      if level a + 1 ≤ M then
        (slowMiddleWeight k M q j l a : ℂ) • T.V (a + step q + step l + step j) w
      else 0 := by
  simp only [slowMiddle, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    countMiddleEmbedding_adjoint, apply_ite (countMiddleEmbedding T _), map_zero, smul_ite,
    smul_zero, Finset.sum_ite_eq', mem_slowMiddleOccupations]
  rfl

theorem slowMiddle_norm_le (T : Columns H (Occupation d)) (k M : ℕ) (q j l : Fin d) :
    ‖slowMiddle T k M q j l‖ ≤ slowMiddlePrice k M := by
  have hPrice := slowMiddlePrice_nonneg k M
  apply ContinuousLinearMap.opNorm_le_bound _ hPrice
  intro v
  let R := slowMiddleOccupations (d := d) M
  let b (a : Occupation d) := (countMiddleEmbedding T a).adjoint v
  let scalar (a : Occupation d) : ℂ := (slowMiddleWeight k M q j l a : ℂ)
  have hO : OrthogonalFamily ℂ (fun _ : Occupation d => T.rem.E)
      (fun a => T.V (a + step q + step l + step j)) :=
    fun a p h u w => T.orthogonal _ _ (fun e =>
      h (add_right_cancel (add_right_cancel (add_right_cancel e)))) u w
  have hNorm : ‖slowMiddle T k M q j l v‖ ^ 2 = ∑ a ∈ R, ‖scalar a • b a‖ ^ 2 := by
    convert hO.norm_sum (fun a => scalar a • b a) R using 2
    simp only [slowMiddle, R, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      countMiddleEmbedding, LinearIsometry.coe_toContinuousLinearMap, map_smul, scalar, b]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hPrice (norm_nonneg _))).mp ?_
  rw [hNorm, mul_pow]
  calc
    _ ≤ ∑ a ∈ R, (slowMiddlePrice k M) ^ 2 * ‖b a‖ ^ 2 := by
      refine Finset.sum_le_sum fun a ha => ?_
      have haM := (mem_slowMiddleOccupations M a).mp ha
      have hScalar : ‖scalar a‖ ≤ slowMiddlePrice k M := by
        simpa only [scalar, Complex.norm_real, Real.norm_eq_abs] using
          slowMiddleWeight_abs_le_price k M q j l a haM
      rw [norm_smul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hScalar 2) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (countMiddle_bessel T R v) (sq_nonneg _)

end QG.Scalar.Integration.RegisteredSplitting
