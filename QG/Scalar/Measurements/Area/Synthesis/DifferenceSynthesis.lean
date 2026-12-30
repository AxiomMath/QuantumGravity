import QG.Scalar.Measurements.Area.Synthesis.DifferenceBounds

/-! Finite sums over the alternatives in each slot, with the common
central exponential retained through the sum. -/

noncomputable section

open Finset

namespace QG.Scalar.Measurements.Area.Synthesis

open private norm_product_le norm_product_sub_le from QG.Scalar.Measurements.Area.Synthesis.DifferenceBounds

/-- The pointwise sum over the choices of a left-linear multiplier or
a mixed pair in each slot. Local approximation errors are weighted by
the modulus of the selected product of coefficients. -/
theorem mixedDifference_sum_choices {ι : Type} [Fintype ι] [DecidableEq ι]
    {Choice : ι → Type} [∀ i, Fintype (Choice i)] [∀ i, DecidableEq (Choice i)]
    (coeff jet : ∀ i, Choice i → ℂ) (value : (∀ i, Choice i) → ℂ)
    (F₀ : ℂ) (E : (∀ i, Choice i) → ℝ)
    (h : ∀ ν, ‖value ν - Complex.exp F₀ * ∏ i, jet i (ν i)‖ ≤ E ν) :
    ‖(∑ ν : ∀ i, Choice i, (∏ i, coeff i (ν i)) * value ν) -
      Complex.exp F₀ * ∏ i, ∑ j, coeff i j * jet i j‖ ≤
      ∑ ν : ∀ i, Choice i, ‖∏ i, coeff i (ν i)‖ * E ν := by
  classical
  rw [Fintype.prod_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  simp only [Finset.prod_mul_distrib]
  rw [show (∏ i, coeff i (ν i)) * value ν -
      Complex.exp F₀ * ((∏ i, coeff i (ν i)) * ∏ i, jet i (ν i)) =
      (∏ i, coeff i (ν i)) * (value ν - Complex.exp F₀ * ∏ i, jet i (ν i)) by ring,
    norm_mul]
  exact mul_le_mul_of_nonneg_left (h ν) (norm_nonneg _)

/-- Remove the common central factor only after the alternatives
have been summed, then replace the slot values by the targets. -/
theorem mixedDifference_remove_centre {ι : Type} [Fintype ι]
    (F₀ : ℂ) (p q : ι → ℂ) {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (hp : ∀ i, ‖p i‖ ≤ B) (hq : ∀ i, ‖q i‖ ≤ B) (h : ∀ i, ‖p i - q i‖ ≤ ε) :
    ‖Complex.exp F₀ * (∏ i, p i) - ∏ i, q i‖ ≤
      ‖Complex.exp F₀ - 1‖ * B ^ Fintype.card ι +
      (Fintype.card ι : ℝ) * ε * B ^ Fintype.card ι := by
  classical
  have he : Complex.exp F₀ * (∏ i, p i) - ∏ i, q i =
      (Complex.exp F₀ - 1) * (∏ i, p i) + ((∏ i, p i) - ∏ i, q i) := by ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [Finset.card_univ] using norm_product_le Finset.univ p (fun i _ => hp i)
  · simpa only [Finset.card_univ] using
      norm_product_sub_le Finset.univ p q hB hε (fun i _ => hp i)
        (fun i _ => hq i) (fun i _ => h i)

end QG.Scalar.Measurements.Area.Synthesis
