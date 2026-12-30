import QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier

/-! The finite outer subtraction window lies in its original common
visible carrier. -/

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson
open private outerDyadic outerVisibleCut outerVisibleBand outerVisibleBand_measurable
  outerVisibleSquare from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier

/-- The square frequency observed by the subtraction window in
Volume I, `sp:I:qu:outer-guards`. -/
def outerSmallSquare (c : Constants) (B : ℝ) {n : ℕ} (k : Shell n) : ℝ :=
  ∑ i : Fin n, if frequency c (k i) ≤ (Real.sqrt B)⁻¹ then frequency c (k i)^2 else 0

/-- Compare the window's square frequency to the visible square and
visible count separately. The hidden part is paid by total energy
times the visibility threshold, even at unbounded occupation. -/
private theorem outerSmallSquare_le (c : Constants) {B : ℝ} (hB : 0 < B) (j : ℕ)
    {n : ℕ} (k : Shell n) :
    outerSmallSquare c B k ≤ (outerVisibleSquare c j).value n k +
      outerVisibleCut j * Body.energy c k ∧
    outerSmallSquare c B k ≤ B⁻¹ *
      (relativeEntry_countBandNumber (outerVisibleBand c j)
        (outerVisibleBand_measurable c j)).value n k +
      outerVisibleCut j * Body.energy c k := by
  have hcut : 0 ≤ outerVisibleCut j := by
    unfold outerVisibleCut outerDyadic
    positivity
  have hBsq : (Real.sqrt B)⁻¹ ^ (2 : ℕ) = B⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hB.le]
  unfold outerSmallSquare Body.energy
  constructor
  · simp only [outerVisibleSquare, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    let h := frequency c (k i)
    have hh : 0 ≤ h := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    change (if h ≤ (Real.sqrt B)⁻¹ then h^2 else 0) ≤
      (if outerVisibleCut j ≤ h then h^2 else 0) + outerVisibleCut j * h
    split_ifs with hs hv hv
    · exact le_add_of_nonneg_right (mul_nonneg hcut hh)
    · exact (by simpa only [zero_add, pow_two] using
        mul_le_mul_of_nonneg_right (le_of_not_ge hv) hh)
    · positivity
    · positivity
  · simp only [relativeEntry_countBandNumber, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    let h := frequency c (k i)
    have hh : 0 ≤ h := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    change (if h ≤ (Real.sqrt B)⁻¹ then h^2 else 0) ≤ B⁻¹ *
      (if outerVisibleCut j ≤ h then 1 else 0) + outerVisibleCut j * h
    split_ifs with hs hv hv
    · rw [mul_one]
      exact (pow_le_pow_left₀ hh hs _).trans
        (hBsq ▸ le_add_of_nonneg_right (mul_nonneg hcut hh))
    · simpa only [mul_zero, zero_add, pow_two] using
        mul_le_mul_of_nonneg_right (le_of_not_ge hv) hh
    · positivity
    · positivity

/-- The actual lower square-floor in the inner window implies both
extra visible tests. The two numerical inequalities are independent
of the shell and can be checked when choosing the first window. -/
theorem outerVisibleCarrier_of_subtraction_window (c : Constants) (first j : ℕ)
    (stage : ℕ → ℕ) {B price : ℝ} (hB : 0 < B)
    {n : ℕ} (k : Shell n) (hSelected : outerVisibleSelected c first j k)
    (hDyad : B/128 ≤ outerDyadic j) (hEnergy : Body.energy c k ≤ 16*B)
    (hSquare : price < outerSmallSquare c B k)
    (hVisible : (1 + (stage j : ℝ))⁻¹ + outerVisibleCut j * (16*B) ≤ price)
    (hCount : 4*B⁻¹ + outerVisibleCut j * (16*B) ≤ price) :
    outerVisibleCarrier c first j stage k := by
  have hcut : 0 ≤ outerVisibleCut j := by
    unfold outerVisibleCut outerDyadic
    positivity
  have hTail := mul_le_mul_of_nonneg_left hEnergy hcut
  obtain ⟨hVisibleSquare, hVisibleCount⟩ := outerSmallSquare_le c hB j k
  refine ⟨hSelected, by linarith, by linarith, ?_⟩
  let t := (Finset.univ : Finset (Fin n)).filter (fun i => k i ∈ outerVisibleBand c j)
  have ht : (relativeEntry_countBandNumber (outerVisibleBand c j)
      (outerVisibleBand_measurable c j)).value n k = (t.card : ℝ) := by
    simp [t, relativeEntry_countBandNumber, Finset.sum_boole]
  rw [ht] at hVisibleCount ⊢
  by_contra hLow
  have hLt : t.card < 5 := by exact_mod_cast lt_of_not_ge hLow
  have hLe : (t.card : ℝ) ≤ 4 := by exact_mod_cast (show t.card ≤ 4 by omega)
  have hCost := mul_le_mul_of_nonneg_left hLe (inv_nonneg.mpr hB.le)
  linarith

end QG.Scalar.Fields
