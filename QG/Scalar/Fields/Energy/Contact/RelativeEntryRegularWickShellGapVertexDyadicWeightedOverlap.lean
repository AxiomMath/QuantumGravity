import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicTailVacuum

/-! Uniform weighted overlap of the actual enlarged dyadic annuli. -/

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson

/-- The exact enlarged physical annulus of a dyad. -/
def wickVertexDyadic_annulus (r ℓ : ℝ) : Set Space3 :=
  {k | ‖k‖ ∈ Icc (1 / (24*r*ℓ)) (6/r)}

theorem wickVertexDyadic_annulus_measurable (r ℓ : ℝ) :
    MeasurableSet (wickVertexDyadic_annulus r ℓ) :=
  measurableSet_Icc.preimage continuous_norm.measurable

/-- Every finite set of enlarged dyadic annuli has the same weighted
overlap bound. The reciprocal stage length makes the estimate uniform
even when the largest stage length grows. -/
theorem wickVertexDyadic_annulus_overlap (d : ℕ) (ℓ : ℕ → ℝ) (hℓ : ∀ n, 0 < ℓ n)
    (s : Finset ℕ) (k : Space3) :
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    ∑ n ∈ s, (if k ∈ wickVertexDyadic_annulus (r n) (ℓ n) then 1 / ℓ n else 0) ≤ 288 := by
  intro r
  let t := s.filter fun n => k ∈ wickVertexDyadic_annulus (r n) (ℓ n)
  rw [← Finset.sum_filter]
  change ∑ n ∈ t, 1 / ℓ n ≤ (288 : ℝ)
  by_cases ht : t.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.sum_empty]
    norm_num
  let m := t.max' ht
  have hPos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hm := (Finset.mem_filter.mp (Finset.max'_mem t ht)).2.2
  change ‖k‖ ≤ 6 / r m at hm
  have hEach (n : ℕ) (hn : n ∈ t) : 1 / ℓ n ≤ 24 * ‖k‖ * r n := by
    have h := (Finset.mem_filter.mp hn).2.1
    change 1 / (24*r n*ℓ n) ≤ ‖k‖ at h
    apply (div_le_iff₀ (hℓ n)).mpr
    have h' := (div_le_iff₀ (mul_pos (mul_pos (by norm_num) (hPos n)) (hℓ n))).mp h
    nlinarith only [h']
  have hSub : t ⊆ Finset.range (m+1) := fun n hn =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' t n hn))
  have hGeometric : (∑ n ∈ Finset.range (m+1), r n) ≤ 2 * r m := by
    change (∑ n ∈ Finset.range (m+1), (2 : ℝ)^(d+n)) ≤ 2 * (2 : ℝ)^(d+m)
    simp_rw [pow_add]
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1), pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d]
  calc
    ∑ n ∈ t, 1 / ℓ n ≤ ∑ n ∈ t, 24 * ‖k‖ * r n := Finset.sum_le_sum hEach
    _ ≤ ∑ n ∈ Finset.range (m+1), 24 * ‖k‖ * r n :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun n _ _ => by positivity)
    _ ≤ (24 * ‖k‖) * (2 * r m) := by rw [← Finset.mul_sum]; gcongr
    _ ≤ 288 := by nlinarith [(le_div_iff₀ (hPos m)).mp hm]

/-- The weighted count inequality on the actual labelled sector, before
any Fock summation or graph limit. -/
theorem wickVertexDyadic_annulus_count_sum (d : ℕ) (ℓ : ℕ → ℝ) (hℓ : ∀ n, 0 < ℓ n)
    (s : Finset ℕ) (m : ℕ) (k : Shell m) :
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let N (n : ℕ) := relativeEntry_countBandNumber (wickVertexDyadic_annulus (r n) (ℓ n))
      (wickVertexDyadic_annulus_measurable _ _)
    ∑ n ∈ s, (N n).value m k / ℓ n ≤ 288 * (m : ℝ) := by
  intro r N
  change (∑ n ∈ s, (∑ i : Fin m, if k i ∈ wickVertexDyadic_annulus (r n) (ℓ n)
    then (1 : ℝ) else 0) / ℓ n) ≤ _
  simp only [Finset.sum_div, ite_div, zero_div]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Fin m, (288 : ℝ) :=
      Finset.sum_le_sum (fun i _ => wickVertexDyadic_annulus_overlap d ℓ hℓ s (k i))
    _ = _ := by simp [mul_comm]

/-- The physical one-leg lower bound gives a weighted energy sum on the
same labelled sector, with no dependence on the number of dyads or on
the stage lengths. -/
theorem wickVertexDyadic_annulus_energy_sum (d : ℕ) (ℓ : ℕ → ℝ) (hℓ : ∀ n, 0 < ℓ n)
    (ħ : ℝ) (hħ : 0 ≤ ħ) (s : Finset ℕ) (m : ℕ) (k : Shell m) :
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let N (n : ℕ) := relativeEntry_countBandNumber (wickVertexDyadic_annulus (r n) (ℓ n))
      (wickVertexDyadic_annulus_measurable _ _)
    ∑ n ∈ s, (ħ / (24*r n*ℓ n)) * (N n).value m k / ℓ n ≤
      288 * (freeTotal ħ k).1 := by
  intro r N
  rw [freeTotal_time, Finset.mul_sum]
  change (∑ n ∈ s, (ħ / (24*r n*ℓ n)) * (∑ i : Fin m,
    if k i ∈ wickVertexDyadic_annulus (r n) (ℓ n) then (1 : ℝ) else 0) / ℓ n) ≤ _
  simp only [Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ∑ n ∈ s, (ħ * ‖k i‖) * (if k i ∈ wickVertexDyadic_annulus (r n) (ℓ n)
      then 1 / ℓ n else 0) := by
      apply Finset.sum_le_sum
      intro n _
      by_cases hi : k i ∈ wickVertexDyadic_annulus (r n) (ℓ n)
      · have hb := hi.1
        change 1 / (24*r n*ℓ n) ≤ ‖k i‖ at hb
        simp only [ite_eq_left hi, mul_one]
        have hLeg : ħ / (24*r n*ℓ n) ≤ ħ * ‖k i‖ := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left hb hħ
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_right hLeg (one_div_nonneg.mpr (hℓ n).le)
      · simp [hi]
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_comm (288 : ℝ)]
      exact mul_le_mul_of_nonneg_left (wickVertexDyadic_annulus_overlap d ℓ hℓ s (k i)) (by positivity)

end QG.Scalar.Fields
