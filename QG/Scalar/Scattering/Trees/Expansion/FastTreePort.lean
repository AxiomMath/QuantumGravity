import QG.Scalar.Scattering.Trees.Expansion.FastTreeProduct

/-! At an endpoint of a connected three-cubic tree every tensor
daughter is an external hard leg. A scalar daughter or the parent
itself may carry the small internal momentum. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open Boson Boson.TensorTests Fields

/-- Cost of the internal leg of an endpoint, or of the shorter of
the two internal legs at the middle vertex. -/
def fastTreeCost (leaf : Bool) (m : ℝ) :=
  if leaf then 1 + (Real.sqrt m)⁻¹ else 1 + (m * Real.sqrt m)⁻¹

theorem fastTreeCost_nonneg (leaf : Bool) {m : ℝ} (hm : 0 < m) : 0 ≤ fastTreeCost leaf m := by
  cases leaf <;> simp only [fastTreeCost, Bool.false_eq_true, ite_false, ite_true] <;> positivity

structure FastTreePort (δ R m : ℝ) (leaf : Bool) (x y : Component)
    (z : Space3 × Space3) : Prop where
  positive : 0 < m
  lower : min δ m ≤ rareReturn_splitLeastLeg z
  upper : rareReturn_splitGreatestLeg z ≤ 2*R
  left : leaf = true → x ≠ sc → δ ≤ ‖z.1‖
  right : leaf = true → y ≠ sc → δ ≤ ‖z.2‖

namespace FastTreePort
variable {δ R m : ℝ} {leaf : Bool} {x y : Component} {z : Space3 × Space3}

theorem legs (h : FastTreePort δ R m leaf x y z) (hδ : 0 < δ) :
    z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ z.1 + z.2 ≠ 0 := by
  simpa only [rareReturn_splitLeastLeg, lt_min_iff, norm_pos_iff] using
    (lt_min hδ h.positive).trans_le h.lower

theorem neg (h : FastTreePort δ R m leaf x y z) :
    FastTreePort δ R m leaf x y (-z) := by
  refine ⟨h.positive,?_,?_,?_,?_⟩
  · simpa only [rareReturn_splitLeastLeg, Prod.fst_neg, Prod.snd_neg, ← neg_add, norm_neg] using h.lower
  · simpa only [rareReturn_splitGreatestLeg, Prod.fst_neg, Prod.snd_neg, ← neg_add, norm_neg] using h.upper
  · simpa using h.left
  · simpa using h.right

end FastTreePort

/-- The unprojected rows have the indicated spins on tensor daughters. -/
def FastTreeRow.daughters (x y : Component) : FastTreeRow → Prop
  | .tensor _ _ _ => x ≠ sc ∧ y ≠ sc
  | .split _ _ => x ≠ sc
  | _ => True

private theorem fastTree_inverse_sqrt {δ m q : ℝ} (hδ : 0 < δ) (hm : 0 < m)
    (hq : min δ m ≤ q) :
    1 + (Real.sqrt q)⁻¹ ≤ (1 + (Real.sqrt δ)⁻¹) * (1 + (Real.sqrt m)⁻¹) := by
  have h := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (lt_min hδ hm)) (Real.sqrt_le_sqrt hq)
  rw [one_div, one_div] at h
  rcases le_total δ m with hd | hd
  · rw [min_eq_left hd] at h
    exact (add_le_add le_rfl h).trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (by positivity)))
  · rw [min_eq_right hd] at h
    exact (add_le_add le_rfl h).trans (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_right (by positivity)))

theorem FastTreeRow.port (c : Constants) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ B ≥ (0 : ℝ), ∀ {m leaf x y z}, FastTreePort δ R m leaf x y z →
      ∀ r : FastTreeRow, r.daughters x y → ‖r.value c z‖ ≤ B * fastTreeCost leaf m := by
  obtain ⟨A,hA,hleft⟩ := FastTreeRow.leaf_price c hδ (mul_pos two_pos hR)
  obtain ⟨D,hD,hmiddle⟩ := FastTreeRow.middle_price c hδ hR
  refine ⟨max (A * (1 + (Real.sqrt δ)⁻¹)) D, hD.trans (le_max_right _ _), ?_⟩
  intro m leaf x y z h r hr
  cases leaf with
  | false =>
    exact (hmiddle z m h.positive h.lower h.upper r).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (fastTreeCost_nonneg false h.positive))
  | true =>
    obtain ⟨hx,hy,hp⟩ := h.legs hδ
    have hq : min δ m ≤ ‖z.1 + z.2‖ :=
      h.lower.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hupper : ‖z.1‖ ≤ 2*R ∧ ‖z.2‖ ≤ 2*R ∧ ‖z.1+z.2‖ ≤ 2*R := by
      simpa only [rareReturn_splitGreatestLeg, max_le_iff] using h.upper
    obtain ⟨q,hmin,hLeaf⟩ : ∃ q, min δ m ≤ q ∧ r.Leaf δ (2*R) q z := by
      cases r with
      | shear _ => exact ⟨m,min_le_right _ _,h.lower⟩
      | tensor a b d =>
        exact ⟨_,hq,⟨h.left rfl hr.1,hupper.1⟩,⟨h.right rfl hr.2,hupper.2.1⟩,rfl⟩
      | merge i j => exact ⟨_,hq,rfl⟩
      | split i j => exact ⟨m,min_le_right _ _,h.left rfl hr,hupper.2.2⟩
    have h₁ := hleft z hx hy hp q ((lt_min hδ h.positive).trans_le hmin) r hLeaf
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_left
      (fastTree_inverse_sqrt hδ h.positive hmin) hA)
    rw [← mul_assoc] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (fastTreeCost_nonneg true h.positive))

end QG.Scalar.Scattering
