import QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

/-! The literal dyadic slabs and their disjoint two-sided boundary
windows, with the exact within-window energy ratios. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Fields

/-- One physical dyadic cut, measured in the laboratory energy. -/
def rareReturn_outerDyadicBoundary (B : ℝ) (j : ℕ) : ℝ := B * 2^j

/-- The initial slab includes zero and all energies below the first cut. -/
def rareReturn_outerDyadicSlab (B : ℝ) : ℕ → Set ℝ
  | 0 => Iio B
  | j+1 => Ico (rareReturn_outerDyadicBoundary B j) (rareReturn_outerDyadicBoundary B (j+1))

/-- The original interval around each common cut. -/
def rareReturn_outerDyadicBoundaryWindow (B : ℝ) (j : ℕ) : Set ℝ :=
  Icc (4 * rareReturn_outerDyadicBoundary B j / 5) (6 * rareReturn_outerDyadicBoundary B j / 5)

private theorem outerDyadicBoundary_succ (B : ℝ) (j : ℕ) :
    rareReturn_outerDyadicBoundary B (j+1) = 2 * rareReturn_outerDyadicBoundary B j := by
  simp only [rareReturn_outerDyadicBoundary, pow_succ]
  ring

private theorem outerDyadicBoundary_pos {B : ℝ} (hB : 0 < B) (j : ℕ) :
    0 < rareReturn_outerDyadicBoundary B j := by
  unfold rareReturn_outerDyadicBoundary
  positivity

private theorem outerDyadicBoundary_mono {B : ℝ} (hB : 0 < B) :
    Monotone (rareReturn_outerDyadicBoundary B) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [outerDyadicBoundary_succ]
  linarith [outerDyadicBoundary_pos hB j]

/-- The slab partition and exact factor-two energy support price. -/
theorem rareReturn_outerDyadicSlab_laws {B : ℝ} (hB : 0 < B) :
    (∀ j, MeasurableSet (rareReturn_outerDyadicSlab B j)) ∧
    Pairwise (fun i j => Disjoint (rareReturn_outerDyadicSlab B i) (rareReturn_outerDyadicSlab B j)) ∧
    (⋃ j, rareReturn_outerDyadicSlab B j) = univ ∧
    ∀ j ≠ 0, ∀ {d : ℝ}, (rareReturn_outerDyadicSlab B j ∩ Iic d).Nonempty →
      rareReturn_outerDyadicSlab B j ⊆ Iic (2*d) := by
  have hMono := outerDyadicBoundary_mono hB
  refine ⟨fun j => ?_, ?_, ?_, ?_⟩
  · cases j
    · exact measurableSet_Iio
    · exact measurableSet_Ico
  · have hij (i j : ℕ) (hij : i < j) :
        Disjoint (rareReturn_outerDyadicSlab B i) (rareReturn_outerDyadicSlab B j) := by
      cases i with
      | zero =>
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hij)
        refine Set.disjoint_left.mpr (fun _ hi hj => ?_)
        have h' : B ≤ rareReturn_outerDyadicBoundary B j := by
          simpa only [rareReturn_outerDyadicBoundary, pow_zero, mul_one] using hMono (Nat.zero_le j)
        exact hi.not_ge (h'.trans hj.1)
      | succ i =>
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        refine Set.disjoint_left.mpr (fun _ hi hj => ?_)
        exact hi.2.not_ge ((hMono (by omega : i+1 ≤ j)).trans hj.1)
    intro i j h
    rcases lt_or_gt_of_ne h with h' | h'
    · exact hij i j h'
    · exact (hij j i h').symm
  · apply Set.eq_univ_iff_forall.mpr
    intro e
    by_cases h : e < B
    · exact Set.mem_iUnion.mpr ⟨0, h⟩
    have he : ∃ j, e < rareReturn_outerDyadicBoundary B j := by
      have hLim : Tendsto (rareReturn_outerDyadicBoundary B) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop hB
      exact ((tendsto_atTop.1 hLim (e+1)).mono (fun _ h' => by linarith)).exists
    let n := Nat.find he
    have hn : e < rareReturn_outerDyadicBoundary B n := Nat.find_spec he
    have hn₀ : n ≠ 0 := by
      intro hh
      rw [hh] at hn
      exact h (by simpa [rareReturn_outerDyadicBoundary] using hn)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn₀
    have hPrev : rareReturn_outerDyadicBoundary B j ≤ e := by
      exact le_of_not_gt (Nat.find_min he (by change j < n; omega))
    have hNext : e < rareReturn_outerDyadicBoundary B (j+1) := by
      rw [← show n = j+1 from hj]
      exact hn
    exact Set.mem_iUnion.mpr ⟨j+1, hPrev, hNext⟩
  · rintro (_ | j) hj d ⟨e, he, hed⟩ u hu
    · exact (hj rfl).elim
    · change u ≤ 2*d
      exact hu.2.le.trans ((outerDyadicBoundary_succ B j).le.trans
        (mul_le_mul_of_nonneg_left (he.1.trans hed) (by norm_num)))

/-- The boundary windows have no overlap and each occupied window has
energy ratio `3/2`. Their common first lower edge is `4B/5`. -/
theorem rareReturn_outerDyadicBoundaryWindow_laws {B : ℝ} (hB : 0 < B) :
    (∀ j, MeasurableSet (rareReturn_outerDyadicBoundaryWindow B j)) ∧
    Pairwise (fun i j => Disjoint (rareReturn_outerDyadicBoundaryWindow B i)
      (rareReturn_outerDyadicBoundaryWindow B j)) ∧
    (∀ j, rareReturn_outerDyadicBoundaryWindow B j ⊆ Ici (4*B/5)) ∧
    ∀ j {d : ℝ}, (rareReturn_outerDyadicBoundaryWindow B j ∩ Iic d).Nonempty →
      rareReturn_outerDyadicBoundaryWindow B j ⊆ Iic ((3/2)*d) := by
  have hMono := outerDyadicBoundary_mono hB
  refine ⟨fun _ => measurableSet_Icc, ?_, ?_, ?_⟩
  · have hij (i j : ℕ) (hij : i < j) : Disjoint (rareReturn_outerDyadicBoundaryWindow B i)
        (rareReturn_outerDyadicBoundaryWindow B j) := by
      refine Set.disjoint_left.mpr (fun _ hi hj => ?_)
      have h := hMono (Nat.succ_le_of_lt hij)
      rw [outerDyadicBoundary_succ] at h
      dsimp only [rareReturn_outerDyadicBoundaryWindow] at hi hj
      exact (not_lt_of_ge hj.1) (hi.2.trans_lt (by linarith [outerDyadicBoundary_pos hB i]))
    intro i j h
    rcases lt_or_gt_of_ne h with h' | h'
    · exact hij i j h'
    · exact (hij j i h').symm
  · intro j u hu
    have h : B ≤ rareReturn_outerDyadicBoundary B j := by
      simpa only [rareReturn_outerDyadicBoundary, pow_zero, mul_one] using hMono (Nat.zero_le j)
    exact (by linarith : 4*B/5 ≤ 4*rareReturn_outerDyadicBoundary B j/5).trans hu.1
  · rintro j d ⟨e, he, hed⟩ u hu
    have h := he.1.trans hed
    change u ≤ (3/2)*d
    exact hu.2.trans (by linarith)

end QG.Scalar.Fields
