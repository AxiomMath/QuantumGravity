import QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeFibre
import QG.Scalar.Fields.Returns.Closing.RareReturnSupportedShear

/-! A single square-root leg of the supported Wick kernel has a logarithmic
bound at the radius of any leg. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Boson.WhiteSymbol
open private cutoff_scale from QG.Boson.DyadicBound
open private signedFree_cutoff_compare freeRatio freeRatio_pos
  from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeFibre

set_option autoImplicit false

/-- Cutoff support compares all three radii and bounds the ratio after
multiplying by the square-root weight of the first leg. -/
theorem labSplitWickRatio (cut : ShearCut) (k : Shell 3) (hw : cut.weight k ≠ 0)
    (i j : Fin 3) :
    let D := 2 * Real.sqrt (Real.log (2 + 2 / ‖k i‖))
    0 < ‖k i‖ ∧ ‖k i‖ ≤ 2 ∧ ‖k j‖ ≤ ‖k i‖ * D ∧
      (∑ l, ‖k l‖) / Real.sqrt (∏ l, ‖k l‖) * Real.sqrt ‖k 0‖ ≤ 3 * D ^ 2 := by
  intro D
  have hPos (l : Fin 3) : 0 < ‖k l‖ :=
    norm_pos_iff.mpr ((weight_small cut k hw).2 l)
  obtain ⟨r, hr, hLarge, _⟩ := cutoff_scale cut k hw
  have hr₁ : 1 ≤ r := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hr
  have hi : ‖k i‖ ≤ 2 := by
    rw [← one_mul ‖k i‖]
    exact (mul_le_mul_of_nonneg_right hr₁ (hPos i).le).trans (hLarge i)
  have hD : 0 < D := freeRatio_pos (hPos i)
  have hLower (l : Fin 3) : ‖k i‖ / D ≤ ‖k l‖ :=
    (signedFree_cutoff_compare cut k hw i l).1.le
  have hUpper (l : Fin 3) : ‖k l‖ ≤ ‖k i‖ * D :=
    (signedFree_cutoff_compare cut k hw i l).2.le
  refine ⟨hPos i, hi, hUpper j, ?_⟩
  have hQuot := div_pos (hPos i) hD
  have hPartner : ‖k i‖ / D ≤ Real.sqrt (‖k 1‖ * ‖k 2‖) := by
    apply (Real.le_sqrt hQuot.le (mul_nonneg (hPos 1).le (hPos 2).le)).mpr
    rw [pow_two]
    exact mul_le_mul (hLower 1) (hLower 2) hQuot.le (hPos 1).le
  have hFactor : Real.sqrt (∏ l, ‖k l‖) =
      Real.sqrt ‖k 0‖ * Real.sqrt (‖k 1‖ * ‖k 2‖) := by
    rw [Fin.prod_univ_three, mul_assoc, Real.sqrt_mul (hPos 0).le]
  have hSum : (∑ l, ‖k l‖) ≤ 3 * (‖k i‖ * D) := by
    calc
      _ ≤ ∑ _ : Fin 3, ‖k i‖ * D := Finset.sum_le_sum fun l _ => hUpper l
      _ = _ := by simp [nsmul_eq_mul]
  have hCancel : (∑ l, ‖k l‖) / Real.sqrt (∏ l, ‖k l‖) * Real.sqrt ‖k 0‖ =
      (∑ l, ‖k l‖) / Real.sqrt (‖k 1‖ * ‖k 2‖) := by
    rw [hFactor, mul_comm (Real.sqrt ‖k 0‖), ← div_div,
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hPos 0)).ne']
  rw [hCancel]
  calc
    _ ≤ (3 * (‖k i‖ * D)) / Real.sqrt (‖k 1‖ * ‖k 2‖) :=
      div_le_div_of_nonneg_right hSum (Real.sqrt_nonneg _)
    _ ≤ (3 * (‖k i‖ * D)) / (‖k i‖ / D) :=
      div_le_div_of_nonneg_left (by positivity) hQuot hPartner
    _ = _ := by field_simp [(hPos i).ne', hD.ne']

/-- The kernel for the actual trilinear shear retains its support and
shell majorant with a logarithmic price in every choice of open leg. -/
theorem labSplitWick_supportedShear {c : Constants} (a : Shear c) :
    ∃ (C : ℝ) (K : Shell 3 → Spins 3 → ℂ), 0 < C ∧
      (∀ s, Measurable fun k => K k s) ∧
      (∀ k s (σ : Equiv.Perm (Fin 3)), K (k ∘ σ) (s ∘ σ) = K k s) ∧
      (∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖)) ∧
      (∀ k s i, ‖K k s‖ ≤ C * shellMajorant a.cut.first (k i)) ∧
      (∀ k s, a.cut.weight k = 0 → K k s = 0) ∧
      ∀ u v w : realFrameSpace, a.A u v w =
        (∑ s : Spins 3, ∫ p, spinTriple (s 0) (s 1) (s 2) (fun k => K k s)
          (frameRep u) (frameRep v) (frameRep w) p).re := by
  obtain ⟨C, K, hC, hMeas, hSymm, hRatio, hShell, hZero, hForm⟩ :=
    rareReturn_supported_shear a
  refine ⟨12 * C, K, by positivity, hMeas, hSymm, ?_, ?_, hZero, hForm⟩
  · intro k s i
    have hLog : 0 ≤ Real.log (2 + 2 / ‖k i‖) :=
      Real.log_nonneg (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg (k i))])
    by_cases hw : a.cut.weight k = 0
    · rw [hZero k s hw, norm_zero, zero_mul]
      exact mul_nonneg (by positivity) hLog
    let D := 2 * Real.sqrt (Real.log (2 + 2 / ‖k i‖))
    calc
      _ ≤ (C * (∑ l, ‖k l‖) / Real.sqrt (∏ l, ‖k l‖)) * Real.sqrt ‖k 0‖ :=
        mul_le_mul_of_nonneg_right (hRatio k s) (Real.sqrt_nonneg _)
      _ = C * ((∑ l, ‖k l‖) / Real.sqrt (∏ l, ‖k l‖) * Real.sqrt ‖k 0‖) := by ring
      _ ≤ C * (3 * D ^ 2) :=
        mul_le_mul_of_nonneg_left (labSplitWickRatio a.cut k hw i i).2.2.2 hC.le
      _ = 12 * C * Real.log (2 + 2 / ‖k i‖) := by
        unfold D
        rw [mul_pow, Real.sq_sqrt hLog]
        ring
  · intro k s i
    exact (hShell k s i).trans (mul_le_mul_of_nonneg_right (by linarith)
      (shellMajorant_nonneg a.cut.first (k i)))

end QG.Scalar.Fields
