import QG.Scalar.Scattering.Trees.Expansion.FastTreeRow
import QG.Scalar.Scattering.Trees.Expansion.FastTreeMajorant

/-! An integrable common bound for three physical rows on independent
internal momenta. The fifth external leg gives the separation. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Fields

theorem FastTreeRow.middle_price (c : Constants) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ C ≥ (0 : ℝ), ∀ z : Space3 × Space3, ∀ m > (0 : ℝ),
      min δ m ≤ rareReturn_splitLeastLeg z → rareReturn_splitGreatestLeg z ≤ 2 * R →
      ∀ r : FastTreeRow, ‖r.value c z‖ ≤ C * (1 + (m * Real.sqrt m)⁻¹) := by
  obtain ⟨B,hB,h⟩ := FastTreeRow.price c
  let D := B * (2 * R)
  let C := D / (δ * Real.sqrt δ) + D
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,fun z m hm hlo hhi r => ?_⟩
  have hu := (lt_min hδ hm).trans_le hlo
  obtain ⟨h₁,h₂,h₃⟩ : 0 < ‖z.1‖ ∧ 0 < ‖z.2‖ ∧ 0 < ‖z.1+z.2‖ := by
    simpa only [rareReturn_splitLeastLeg, lt_min_iff] using hu
  have hp := h z (norm_pos_iff.mp h₁) (norm_pos_iff.mp h₂) (norm_pos_iff.mp h₃) r
  have he : ‖r.value c z‖ ≤ D / (min δ m * Real.sqrt (min δ m)) :=
    hp.trans (div_le_div₀ hD (mul_le_mul_of_nonneg_left hhi hB)
      (mul_pos (lt_min hδ hm) (Real.sqrt_pos.mpr (lt_min hδ hm)))
      (mul_le_mul hlo (Real.sqrt_le_sqrt hlo) (Real.sqrt_nonneg _) hu.le))
  rcases le_total δ m with h' | h'
  · rw [min_eq_left h'] at he
    exact he.trans ((le_add_of_nonneg_right hD).trans
      (le_mul_of_one_le_right hC (le_add_of_nonneg_right (by positivity))))
  · rw [min_eq_right h', div_eq_mul_inv] at he
    exact he.trans (mul_le_mul (le_add_of_nonneg_left (by positivity))
      (le_add_of_nonneg_left zero_le_one) (by positivity) hC)

/-- The two endpoint rows have internal momenta k₀ and k₁. The central
leg, of length at least δ, is a signed sum of these momenta. -/
theorem fastTree_product (c : Constants) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ B ≥ (0 : ℝ), ∀ k : Shell 4, k 0 ≠ 0 → k 1 ≠ 0 → δ ≤ ‖k 0‖ + ‖k 1‖ →
      ∀ (x y z : Space3 × Space3) (r s t : FastTreeRow),
        x.1 ≠ 0 → x.2 ≠ 0 → x.1 + x.2 ≠ 0 → r.Leaf δ R ‖k 0‖ x →
        y.1 ≠ 0 → y.2 ≠ 0 → y.1 + y.2 ≠ 0 → s.Leaf δ R ‖k 1‖ y →
        min δ (min ‖k 0‖ ‖k 1‖) ≤ rareReturn_splitLeastLeg z →
        rareReturn_splitGreatestLeg z ≤ 2 * R →
        ‖r.value c x * s.value c y * t.value c z‖ ≤ B * fastTree_envelope k := by
  obtain ⟨A,hA,hleaf⟩ := FastTreeRow.leaf_price c hδ hR
  obtain ⟨D,_,hmiddle⟩ := FastTreeRow.middle_price c hδ hR
  obtain ⟨B,hB,h⟩ := fastTree_majorant (half_pos hδ) (hA.trans (le_max_left A D))
  refine ⟨B,hB,fun k h₀ h₁ hsep x y z r s t hx hy hz hr hx' hy' hz' hs hl hu => ?_⟩
  have h₀' := norm_pos_iff.mpr h₀
  have h₁' := norm_pos_iff.mpr h₁
  have he : δ / 2 ≤ max ‖k 0‖ ‖k 1‖ := by
    linarith [le_max_left ‖k 0‖ ‖k 1‖, le_max_right ‖k 0‖ ‖k 1‖]
  exact h h₀' h₁' he
    ((hleaf x hx hy hz _ h₀' r hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    ((hleaf y hx' hy' hz' _ h₁' s hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    ((hmiddle z _ (lt_min h₀' h₁') hl hu t).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

end QG.Scalar.Scattering
