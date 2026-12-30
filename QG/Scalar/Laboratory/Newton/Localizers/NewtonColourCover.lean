import QG.Scalar.Fields.Returns.Closing.RareReturnOuterDyadicSlabs

/-! Local coverage by the registered colour slabs and boundary windows. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open Fields
open private outerDyadicBoundary_pos outerDyadicBoundary_succ
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDyadicSlabs

set_option autoImplicit false

/-- Each full boundary window lies in the two adjacent slabs. -/
theorem newton_colour_adjacent {B : ℝ} (hB : 0 < B) (j : ℕ) :
    rareReturn_outerDyadicBoundaryWindow B j ⊆
      rareReturn_outerDyadicSlab B j ∪ rareReturn_outerDyadicSlab B (j + 1) := by
  intro x hx
  obtain ⟨hxLo, hxHi⟩ : 4 * rareReturn_outerDyadicBoundary B j / 5 ≤ x ∧
      x ≤ 6 * rareReturn_outerDyadicBoundary B j / 5 := hx
  by_cases hxj : x < rareReturn_outerDyadicBoundary B j
  · left
    cases j with
    | zero =>
      change x < B
      simpa only [rareReturn_outerDyadicBoundary, pow_zero, mul_one] using hxj
    | succ j =>
      rw [outerDyadicBoundary_succ B j] at hxLo
      exact ⟨by linarith only [hxLo, outerDyadicBoundary_pos hB j], hxj⟩
  · right
    refine ⟨le_of_not_gt hxj, ?_⟩
    rw [outerDyadicBoundary_succ]
    linarith only [hxHi, outerDyadicBoundary_pos hB j]

/-- The narrow band lies in a boundary window or in a single slab. In each
case the registered neighboring pieces fit inside the wider energy band. -/
theorem newton_colour_cover {B d : ℝ} (hB : 0 < B) (hd : 4 * B ≤ d) :
    let I := rareReturn_outerDyadicSlab B
    let J := rareReturn_outerDyadicBoundaryWindow B
    let P := Icc (d - 4 * (d / 1000)) (d + 4 * (d / 1000))
    let H := Icc (d / 4) (4 * d)
    (∃ j, P ⊆ J j ∧ J j ⊆ H ∧ I j ⊆ H ∧ I (j + 1) ⊆ H) ∨
      (∃ j, P ⊆ I (j + 1) ∧ I (j + 1) ⊆ H ∧ J j ⊆ H ∧ J (j + 1) ⊆ H) := by
  intro I J P H
  let b := rareReturn_outerDyadicBoundary B
  have hSucc (j : ℕ) : b (j + 1) = 2 * b j := outerDyadicBoundary_succ B j
  have hdPos : 0 < d := by linarith only [hB, hd]
  have hMem : d ∈ ⋃ j, I j := by
    change d ∈ ⋃ j, rareReturn_outerDyadicSlab B j
    rw [(rareReturn_outerDyadicSlab_laws hB).2.2.1]
    exact mem_univ _
  obtain ⟨k, hk⟩ := mem_iUnion.mp hMem
  have hk₀ : k ≠ 0 := by
    intro h
    subst k
    have hInitial : d < B := hk
    linarith only [hB, hd, hInitial]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀
  obtain ⟨hLo, hHi⟩ : b j ≤ d ∧ d < b (j + 1) := hk
  rw [hSucc] at hHi
  have hb : 0 < b j := outerDyadicBoundary_pos hB j
  have hSlab (i : ℕ) (hl : d / 4 ≤ b i) (hu : 2 * b i ≤ 4 * d) :
      I (i + 1) ⊆ H := by
    intro x hx
    obtain ⟨hxLo, hxHi⟩ : b i ≤ x ∧ x < b (i + 1) := hx
    rw [hSucc] at hxHi
    exact ⟨hl.trans hxLo, hxHi.le.trans hu⟩
  have hHere : I (j + 1) ⊆ H :=
    hSlab j (by linarith only [hHi, hb]) (by linarith only [hLo, hdPos])
  have hLeftWindow : J j ⊆ H :=
    Icc_subset_Icc (by linarith only [hHi, hb]) (by linarith only [hLo, hdPos])
  have hRightWindow : J (j + 1) ⊆ H := by
    change Icc (4 * b (j + 1) / 5) (6 * b (j + 1) / 5) ⊆ H
    rw [hSucc]
    exact Icc_subset_Icc (by linarith only [hHi, hb]) (by linarith only [hLo, hdPos])
  by_cases hLeft : d ≤ (11 / 10 : ℝ) * b j
  · have hj₀ : j ≠ 0 := by
      intro h
      subst j
      have hFirst : d < 2 * B := by
        simpa only [b, rareReturn_outerDyadicBoundary, pow_zero, mul_one] using hHi
      linarith only [hB, hd, hFirst]
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj₀
    have hPrev : b j = 2 * b i := hi ▸ hSucc i
    refine Or.inl ⟨j, ?_, hLeftWindow, ?_, hHere⟩
    · exact Icc_subset_Icc (by linarith only [hLo, hb]) (by linarith only [hLeft, hb])
    · rw [hi]
      exact hSlab i (by linarith only [hPrev, hHi]) (by linarith only [hPrev, hLo, hdPos])
  · by_cases hRight : (19 / 10 : ℝ) * b j ≤ d
    · refine Or.inl ⟨j + 1, ?_, hRightWindow, hHere,
        hSlab (j + 1) (by rw [hSucc]; linarith only [hHi, hb])
          (by rw [hSucc]; linarith only [hLo])⟩
      change P ⊆ Icc (4 * b (j + 1) / 5) (6 * b (j + 1) / 5)
      rw [hSucc]
      exact Icc_subset_Icc (by linarith only [hRight, hb]) (by linarith only [hHi, hb])
    · refine Or.inr ⟨j, ?_, hHere, hLeftWindow, hRightWindow⟩
      change Icc (d - 4 * (d / 1000)) (d + 4 * (d / 1000)) ⊆ Ico (b j) (b (j + 1))
      rw [hSucc, Icc_subset_Ico_iff (by linarith only [hdPos])]
      exact ⟨by linarith only [lt_of_not_ge hLeft, hb],
        by linarith only [lt_of_not_ge hRight, hb]⟩

end QG.Scalar.Laboratory
