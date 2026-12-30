import Mathlib.NumberTheory.Harmonic.Bounds

/-! Even addresses ordered by the product of the one-based private indices. -/

namespace QG.Scalar.Binding.PrivateAddress

private def weight (p : ℕ × ℕ) : ℕ :=
  (p.1 + 1) * (p.2 + 1)

private def precedes (p r : ℕ × ℕ) : Prop :=
  weight p < weight r ∨
    weight p = weight r ∧ (p.1 < r.1 ∨ p.1 = r.1 ∧ p.2 < r.2)

private instance (p r : ℕ × ℕ) : Decidable (precedes p r) := by
  unfold precedes
  infer_instance

private theorem precedes_weight_le {p r : ℕ × ℕ} (h : precedes p r) : weight p ≤ weight r :=
  h.elim Nat.le_of_lt (fun he => he.1.le)

private theorem precedes_irrefl (p : ℕ × ℕ) : ¬ precedes p p := by
  simp [precedes]

private theorem precedes_trans {p r s : ℕ × ℕ} (hp : precedes p r) (hr : precedes r s) :
    precedes p s := by
  unfold precedes at *
  omega

private theorem precedes_total {p r : ℕ × ℕ} (h : p ≠ r) : precedes p r ∨ precedes r p := by
  have hne : p.1 ≠ r.1 ∨ p.2 ≠ r.2 := by
    by_contra! hEq
    exact h (Prod.ext hEq.1 hEq.2)
  unfold precedes
  omega

private def row (B β : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (B / (β + 1))).map ⟨fun q => (β, q), fun _ _ h => congrArg Prod.snd h⟩

private def productBox (B : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range B).biUnion (row B)

private theorem mem_row {B β : ℕ} {p : ℕ × ℕ} :
    p ∈ row B β ↔ p.1 = β ∧ p.2 < B / (β + 1) := by
  rw [row, Finset.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨rfl, Finset.mem_range.mp hq⟩
  · rintro ⟨rfl, hq⟩
    exact ⟨p.2, Finset.mem_range.mpr hq, Prod.eta p⟩

private theorem mem_productBox {B : ℕ} {p : ℕ × ℕ} :
    p ∈ productBox B ↔ weight p ≤ B := by
  simp only [productBox, Finset.mem_biUnion, Finset.mem_range, mem_row]
  constructor
  · rintro ⟨β, _, rfl, hq⟩
    have hq' := (Nat.le_div_iff_mul_le (Nat.succ_pos p.1)).mp (Nat.succ_le_of_lt hq)
    simpa only [weight, Nat.mul_comm] using hq'
  · intro hp
    have hβ := (Nat.le_mul_of_pos_right (p.1 + 1) (Nat.succ_pos p.2)).trans hp
    refine ⟨p.1, hβ, rfl, Nat.lt_of_succ_le ?_⟩
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos p.1)).mpr
    simpa only [weight, Nat.mul_comm] using hp

private theorem card_productBox (B : ℕ) :
    (productBox B).card = ∑ β ∈ Finset.range B, B / (β + 1) := by
  unfold productBox
  rw [Finset.card_biUnion]
  · simp [row]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    exact hij ((mem_row.mp hpi).1.symm.trans (mem_row.mp hpj).1)

private def predecessors (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (productBox (weight p)).filter (fun r => precedes r p)

private theorem mem_predecessors {p r : ℕ × ℕ} : r ∈ predecessors p ↔ precedes r p := by
  rw [predecessors, Finset.mem_filter, mem_productBox]
  exact and_iff_right_of_imp precedes_weight_le

/-- Twice the number of pairs of smaller product, including only the earlier lexicographic
pairs at equal product. -/
def address (β q : ℕ) : ℕ :=
  2 * (predecessors (β,q)).card

private theorem address_lt {p r : ℕ × ℕ} (h : precedes p r) :
    address p.1 p.2 < address r.1 r.2 := by
  have hproper : predecessors p ⊂ predecessors r := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro s hs
      exact mem_predecessors.mpr (precedes_trans (mem_predecessors.mp hs) h)
    · intro he
      have hp : p ∈ predecessors r := mem_predecessors.mpr h
      rw [← he] at hp
      exact precedes_irrefl p (mem_predecessors.mp hp)
  exact Nat.mul_lt_mul_of_pos_left (Finset.card_lt_card hproper) (by decide)

theorem address_injective : Function.Injective (fun p : ℕ × ℕ => address p.1 p.2) := by
  intro p r he
  by_contra hne
  rcases precedes_total hne with h | h
  · exact (ne_of_lt (address_lt h)) he
  · exact (ne_of_gt (address_lt h)) he

theorem address_even (β q : ℕ) : Even (address β q) := by
  exact ⟨(predecessors (β,q)).card, two_mul _⟩

/-- The count of pairs whose one-based product is at most B is bounded by B times
the harmonic sum, and thus by B (1 + log B). -/
theorem harmonic_count_le (B : ℕ) :
    ((∑ β ∈ Finset.range B, B / (β + 1) : ℕ) : ℝ) ≤ (B : ℝ) * (1 + Real.log B) := by
  rw [Nat.cast_sum]
  calc
    ∑ β ∈ Finset.range B, ((B / (β + 1) : ℕ) : ℝ)
        ≤ ∑ β ∈ Finset.range B, (B : ℝ) / ((β + 1 : ℕ) : ℝ) :=
      Finset.sum_le_sum (fun _ _ => Nat.cast_div_le)
    _ = (B : ℝ) * (harmonic B : ℝ) := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
        Finset.mul_sum, div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log B) (Nat.cast_nonneg B)

/-- The full working box fits strictly inside the radix under the manuscript's bound. -/
theorem boxD {β q n d N : ℕ} (hβ : β < n) (hq : q < 8*d+1)
    (hN : let B := n * (8*d+1); (2 : ℝ) * B * (1 + Real.log B) ≤ N) :
    address β q < N := by
  let B := n * (8*d+1)
  let p := (β,q)
  have hp : weight p ≤ B := Nat.mul_le_mul (Nat.succ_le_of_lt hβ) (Nat.succ_le_of_lt hq)
  have hproper : predecessors p ⊂ productBox B := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro r hr
      exact mem_productBox.mpr ((precedes_weight_le (mem_predecessors.mp hr)).trans hp)
    · intro he
      have hm : p ∈ productBox B := mem_productBox.mpr hp
      rw [← he] at hm
      exact precedes_irrefl p (mem_predecessors.mp hm)
  have hcard : (predecessors p).card < ∑ j ∈ Finset.range B, B / (j + 1) := by
    rw [← card_productBox B]
    exact Finset.card_lt_card hproper
  have hcast : ((predecessors p).card : ℝ) < ((∑ j ∈ Finset.range B, B / (j + 1) : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have hb : ((predecessors p).card : ℝ) < (B : ℝ) * (1 + Real.log B) :=
    hcast.trans_le (harmonic_count_le B)
  have ha : (2 : ℝ) * (predecessors p).card < (N : ℝ) := by
    refine (mul_lt_mul_of_pos_left hb (by norm_num : (0 : ℝ) < 2)).trans_le ?_
    rw [← mul_assoc]
    exact hN
  exact_mod_cast ha

end QG.Scalar.Binding.PrivateAddress
