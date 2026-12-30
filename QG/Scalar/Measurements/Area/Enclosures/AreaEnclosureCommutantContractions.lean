import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantNumberBudget

/-! The bounded one-particle factors used on paired and retained legs. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral

namespace QG.Scalar.Laboratory.Enlargement

open private enclosureFourthWeight_measurable from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantNumberBudget

private def pairedSymbol (k : ℝ) : ℂ :=
  ((max 1 (Real.exp (k / 4)))⁻¹ : ℝ)

private def retainedSymbol (k : ℝ) : ℂ :=
  (Real.exp (k / 4) / max 1 (Real.exp (k / 4)) : ℝ)

private theorem pairedSymbol_bound (k : ℝ) : ‖pairedSymbol k‖ ≤ 1 := by
  have h : (1 : ℝ) ≤ max 1 (Real.exp (k / 4)) := le_max_left _ _
  rw [pairedSymbol, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h))]
  exact inv_le_one_of_one_le₀ h

private theorem retainedSymbol_bound (k : ℝ) : ‖retainedSymbol k‖ ≤ 1 := by
  have h : (0 : ℝ) < max 1 (Real.exp (k / 4)) := zero_lt_one.trans_le (le_max_left _ _)
  rw [retainedSymbol, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) h.le), div_le_one h]
  exact le_max_right _ _

private theorem pairedSymbol_bb : IsBoundedBorel pairedSymbol :=
  ⟨by unfold pairedSymbol; fun_prop, 1, pairedSymbol_bound⟩

private theorem retainedSymbol_bb : IsBoundedBorel retainedSymbol :=
  ⟨by unfold retainedSymbol; fun_prop, 1, retainedSymbol_bound⟩

/-- The same `R_*` image gives both the original paired leg and the
quarter-weighted retained leg through everywhere-defined contractions. -/
theorem enclosureFourthWeight_contractions (KR : Spectrum areaEnclosureScreenHilbert) :
    ∃ P T : dialScreen →L[ℂ] dialScreen, ‖P‖ ≤ 1 ∧ ‖T‖ ≤ 1 ∧
      ∀ {a r q}, Graph (KR.mult enclosureFourthWeight) a r →
        Graph (KR.mult (enclosureExpSymbol (1 / 4))) a q →
        P r = a ∧ T r = q := by
  refine ⟨KR.bounded pairedSymbol, KR.bounded retainedSymbol,
    boundedNorm KR pairedSymbol_bb zero_le_one pairedSymbol_bound,
    boundedNorm KR retainedSymbol_bb zero_le_one retainedSymbol_bound, ?_⟩
  intro a r q hr hq
  have hP : pairedSymbol * enclosureFourthWeight = 1 := by
    funext k
    have h : (max 1 (Real.exp (k / 4)) : ℝ) ≠ 0 :=
      (zero_lt_one.trans_le (le_max_left _ _)).ne'
    change Complex.ofReal ((max 1 (Real.exp (k / 4)))⁻¹) *
      Complex.ofReal (max 1 (Real.exp (k / 4))) = 1
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ h, Complex.ofReal_one]
  have hT : retainedSymbol * enclosureFourthWeight = enclosureExpSymbol (1 / 4) := by
    funext k
    have h : (max 1 (Real.exp (k / 4)) : ℝ) ≠ 0 :=
      (zero_lt_one.trans_le (le_max_left _ _)).ne'
    change Complex.ofReal (Real.exp (k / 4) / max 1 (Real.exp (k / 4))) *
      Complex.ofReal (max 1 (Real.exp (k / 4))) = _
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ h, enclosureExpSymbol]
    congr 2
    ring
  have hp := boundedAfterGraph enclosureFourthWeight_measurable pairedSymbol_bb hr
  have ht := boundedAfterGraph enclosureFourthWeight_measurable retainedSymbol_bb hr
  rw [hP] at hp
  rw [hT] at ht
  exact ⟨graphUnique hp (graphOne KR a), graphUnique ht hq⟩

end QG.Scalar.Laboratory.Enlargement
