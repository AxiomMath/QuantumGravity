import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptDates

/-! The weighted spectral coverage in the receipt follows from actual
disjoint packet supports and a large set of unchanged plateaux. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped Topology ENNReal Classical

namespace QG.Scalar.Binding

/-- The rescaled density of one band in the spectral exhaustion. -/
def receiptDensity {F : Barrier} (s : Body.Span F) (i : Fin s.n) (z : ℝ) :=
  (s.g i).g z ^ 2 * (2 * Real.pi / (s.g i).sep)

def receiptModeDensity {F : Barrier} (s : Body.Span F) (j : ModeIndex) (z : ℝ) : ℝ :=
  ∑ i, if s.tags i = j then receiptDensity s i z else 0

private theorem receiptDensity_continuous {F : Barrier} (s : Body.Span F) (i : Fin s.n) :
    Continuous (receiptDensity s i) := by
  have hc : Continuous (fun z => ((s.g i).g z : ℂ)) := ((s.g i).positive.2.1 0).continuous
  have hr : Continuous (s.g i).g := by
    simpa only [Function.comp_def, Complex.ofReal_re] using Complex.continuous_re.comp hc
  exact (hr.pow 2).mul_const _

private theorem receiptDensity_nonneg {F : Barrier} (s : Body.Span F) (i : Fin s.n) (z : ℝ) :
    0 ≤ receiptDensity s i z :=
  mul_nonneg (sq_nonneg _) (div_nonneg (by positivity) (s.g i).positive.1.le)

private theorem receiptModeDensity_continuous {F : Barrier} (s : Body.Span F) (j : ModeIndex) :
    Continuous (receiptModeDensity s j) := by
  unfold receiptModeDensity
  apply continuous_finsetSum
  intro i _
  by_cases h : s.tags i = j
  · simpa only [h, ↓reduceIte] using receiptDensity_continuous s i
  · simpa only [h, ↓reduceIte] using continuous_const (y := (0 : ℝ))

private theorem receiptModeDensity_nonneg {F : Barrier} (s : Body.Span F) (j : ModeIndex) (z : ℝ) :
    0 ≤ receiptModeDensity s j z := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact receiptDensity_nonneg s i z
  · exact le_rfl

theorem receiptModeDensity_at {F : Barrier} (s : Body.Span F) {j : ModeIndex} {i : Fin s.n}
    (hi : s.tags i = j) {z : ℝ} (hz : z ∈ tsupport (s.g i).g) :
    receiptModeDensity s j z = receiptDensity s i z := by
  unfold receiptModeDensity
  rw [Finset.sum_eq_single i, ite_eq_left hi]
  · intro k _ hk
    by_cases ht : s.tags k = j
    · rw [ite_eq_left ht]
      have hd := s.apart hk (ht.trans hi.symm)
      have hs : z ∉ tsupport (s.g k).g := fun h => Set.disjoint_left.mp hd h hz
      have hzero : (s.g k).g z = 0 := by
        by_contra h
        exact hs (subset_tsupport _ h)
      simp [receiptDensity, hzero]
    · exact ite_eq_right ht
  · simp

theorem receiptModeDensity_le_one {F : Barrier} (s : Body.Span F)
    (hmax : ∀ i z, receiptDensity s i z ≤ 1) (j : ModeIndex) (z : ℝ) :
    receiptModeDensity s j z ≤ 1 := by
  by_cases h : ∃ i, s.tags i = j ∧ z ∈ tsupport (s.g i).g
  · obtain ⟨i, hi, hz⟩ := h
    rw [receiptModeDensity_at s hi hz]
    exact hmax i z
  · apply (le_of_eq (b := 0) ?_).trans zero_le_one
    unfold receiptModeDensity
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hi
    · have hz : (s.g i).g z = 0 := by
        by_contra hz
        exact h ⟨i, hi, subset_tsupport _ hz⟩
      simp [receiptDensity, hz]
    · rfl

theorem receiptModeDensity_integral {F : Barrier} (s : Body.Span F) (j : ModeIndex) (a b : ℝ) :
    (∫ z in Icc a b, receiptModeDensity s j z) =
      ∑ i, if s.tags i = j then ∫ z in Icc a b, receiptDensity s i z else 0 := by
  unfold receiptModeDensity
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  · intro i _
    by_cases hi : s.tags i = j
    · simp only [ite_eq_left hi]
      change IntegrableOn (receiptDensity s i) (Icc a b) volume
      exact (receiptDensity_continuous s i).continuousOn.integrableOn_compact isCompact_Icc
    · simp [hi]

/-- Both coverage tests are controlled by the same uncovered plateau
length. The integrals are with respect to Lebesgue measure, on any compact
interval. -/
theorem receiptCoverage_errors {F : Barrier} (s : Body.Span F) (j : ModeIndex)
    (hmax : ∀ i z, receiptDensity s i z ≤ 1) {a b : ℝ} (hab : a ≤ b)
    {P : Set ℝ} (hP : MeasurableSet P)
    (hband : P ⊆ ⋃ i, ⋃ (_ : s.tags i = j), (s.edges i).range)
    (hplateau : ∀ z ∈ P, receiptModeDensity s j z = 1) :
    volume.real (Icc a b \ ⋃ i, ⋃ (_ : s.tags i = j), (s.edges i).range) ≤
      volume.real (Icc a b \ P) ∧
    0 ≤ (b - a) - (∫ z in Icc a b, receiptModeDensity s j z) ∧
    (b - a) - (∫ z in Icc a b, receiptModeDensity s j z) ≤ volume.real (Icc a b \ P) := by
  have hbounded : volume (Icc a b \ P) ≠ ∞ :=
    ne_top_of_le_ne_top (measure_Icc_lt_top.ne) (measure_mono sdiff_subset)
  refine ⟨measureReal_mono (sdiff_subset_sdiff_right hband) hbounded, ?_⟩
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have hμ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hi : Integrable (receiptModeDensity s j) μ :=
    (receiptModeDensity_continuous s j).continuousOn.integrableOn_compact isCompact_Icc
  have herror : (b - a) - (∫ z in Icc a b, receiptModeDensity s j z) =
      ∫ z, (1 - receiptModeDensity s j z) ∂μ := by
    rw [integral_sub (integrable_const _) hi, integral_const, smul_eq_mul, mul_one]
    simpa [μ] using (Real.volume_real_Icc_of_le hab).symm
  rw [herror]
  constructor
  · exact integral_nonneg fun z => sub_nonneg.mpr (receiptModeDensity_le_one s hmax j z)
  · have hcomp : (∫ z, Pᶜ.indicator (fun _ => (1 : ℝ)) z ∂μ) = volume.real (Icc a b \ P) := by
      rw [integral_indicator_const _ hP.compl, smul_eq_mul, mul_one]
      unfold μ Measure.real
      rw [Measure.restrict_apply hP.compl, inter_comm, sdiff_eq]
    rw [← hcomp]
    refine integral_mono ((integrable_const _).sub hi) ((integrable_const _).indicator hP.compl) ?_
    intro z
    by_cases hz : z ∈ P
    · simp [hz, hplateau z hz]
    · simpa [hz] using receiptModeDensity_nonneg s j z

end QG.Scalar.Binding
