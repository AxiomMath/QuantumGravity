import QG.Scalar.Fields.Returns.Closing.RareReturnOuterCommonWindow

/-! Shell identities for the two factors of the visible and hidden Fock cut. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields
open private outerDyadic outerVisibleCut outerVisibleBand outerVisibleBand_measurable
  outerVisibleSquare from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

theorem visible_zero_value (c : Constants) {n : ℕ} (k : Shell n) :
    (rareReturn_outerVisibleObservable c 0).value n k = Body.energy c k := by
  change rareReturn_outerVisibleEnergy c 0 k = Body.energy c k
  unfold rareReturn_outerVisibleEnergy Body.energy
  exact Finset.sum_congr rfl fun l _ => ite_eq_left
    (show 0 ≤ frequency c (k l) from mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

variable {a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) (k : Shell n)

private theorem sum_split_shell (f : Space3 → ℝ) :
    (∑ j, f (k j)) = (∑ j, f (k (e (Sum.inl j)))) + ∑ j, f (k (e (Sum.inr j))) := by
  rw [← Equiv.sum_comp e (fun j => f (k j)), Fintype.sum_sum_type]

/-- The body energy adds across any partition of the occupied slots. -/
theorem bodyEnergy_split (c : Constants) :
    Body.energy c k = Body.energy c (k ∘ e ∘ Sum.inl) + Body.energy c (k ∘ e ∘ Sum.inr) :=
  sum_split_shell e k (frequency c)

/-- The truncated square sum adds across any partition of the occupied slots. -/
theorem outerSmallSquare_split (c : Constants) (B : ℝ) :
    outerSmallSquare c B k =
      outerSmallSquare c B (k ∘ e ∘ Sum.inl) + outerSmallSquare c B (k ∘ e ∘ Sum.inr) :=
  sum_split_shell e k (fun p => if frequency c p ≤ (Real.sqrt B)⁻¹ then frequency c p ^ 2 else 0)

/-- A later visibility cut keeps every left slot, and still tests the right slots
at its own threshold. -/
theorem outerVisibleEnergy_split (c : Constants) {i l : ℕ} (hil : i ≤ l)
    (hleft : ∀ j, k (e (Sum.inl j)) ∈ {p : Space3 | frequency c p < (r i ^ 4)⁻¹}ᶜ) :
    rareReturn_outerVisibleEnergy c (r l ^ 4)⁻¹ k =
      Body.energy c (k ∘ e ∘ Sum.inl) +
        rareReturn_outerVisibleEnergy c (r l ^ 4)⁻¹ (k ∘ e ∘ Sum.inr) := by
  have hPow : r i ^ 4 ≤ r l ^ 4 := by
    unfold r
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hil) 4
  have hCut : (r l ^ 4)⁻¹ ≤ (r i ^ 4)⁻¹ := inv_anti₀ (by unfold r; positivity) hPow
  have hVisible (j : Fin a) : (r l ^ 4)⁻¹ ≤ frequency c (k (e (Sum.inl j))) :=
    hCut.trans (not_lt.mp (hleft j))
  unfold rareReturn_outerVisibleEnergy Body.energy
  rw [sum_split_shell e k (fun p => if (r l ^ 4)⁻¹ ≤ frequency c p then frequency c p else 0)]
  simp only [Function.comp_apply, hVisible, ite_true]

private theorem not_mem_outerVisibleBand_right (c : Constants) {i : ℕ}
    (hright : ∀ j, k (e (Sum.inr j)) ∈ {p : Space3 | frequency c p < (r i ^ 4)⁻¹})
    (j : Fin b) : k (e (Sum.inr j)) ∉ outerVisibleBand c i := by
  change ¬ (r i ^ 4)⁻¹ ≤ frequency c (k (e (Sum.inr j)))
  exact (show frequency c (k (e (Sum.inr j))) < (r i ^ 4)⁻¹ from hright j).not_ge

/-- The visible square at the splitting cut is determined by the left shell. -/
theorem outerVisibleSquare_split (c : Constants) {i : ℕ}
    (hright : ∀ j, k (e (Sum.inr j)) ∈ {p : Space3 | frequency c p < (r i ^ 4)⁻¹}) :
    (outerVisibleSquare c i).value n k = (outerVisibleSquare c i).value a (k ∘ e ∘ Sum.inl) := by
  simp only [outerVisibleSquare, Function.comp_apply]
  rw [sum_split_shell e k (fun p => if p ∈ outerVisibleBand c i then frequency c p ^ 2 else 0)]
  simp only [not_mem_outerVisibleBand_right e k c hright, ite_false, Finset.sum_const_zero, add_zero]

/-- The visible band count at the splitting cut is determined by the left shell. -/
theorem outerVisibleCount_split (c : Constants) {i : ℕ}
    (hright : ∀ j, k (e (Sum.inr j)) ∈ {p : Space3 | frequency c p < (r i ^ 4)⁻¹}) :
    (relativeEntry_countBandNumber (outerVisibleBand c i)
      (outerVisibleBand_measurable c i)).value n k =
      (relativeEntry_countBandNumber (outerVisibleBand c i)
        (outerVisibleBand_measurable c i)).value a (k ∘ e ∘ Sum.inl) := by
  simp only [relativeEntry_countBandNumber, Function.comp_apply]
  rw [sum_split_shell e k (fun p => if p ∈ outerVisibleBand c i then 1 else 0)]
  simp only [not_mem_outerVisibleBand_right e k c hright, ite_false, Finset.sum_const_zero, add_zero]


end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
