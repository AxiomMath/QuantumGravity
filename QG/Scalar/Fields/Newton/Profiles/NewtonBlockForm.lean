import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarseTails

/-! Quadratic-form bounds for a bounded trial block at its splitting energy. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral
open QG.Scalar.Binding.BoundedBlockSpectrum (boundedSpectrum boundedSpectrum_operator)
open private complement_upper_cut from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarseTails

set_option autoImplicit false

private theorem newton_block_shifted_diag {H : Hilbert} (T : Op H) (hT : IsSelfAdjoint T)
    (b : ℝ) {U : Set ℝ} (hU : MeasurableSet U) (v : H.E) :
    let A := boundedSpectrum T hT
    let u := A.P U v
    (⟪v, T u - b • u⟫_ℂ).re = ∫ e, U.indicator (fun e => e - b) e ∂A.law v := by
  intro A u
  let f : ℝ → ℂ := fun e => ((e - b : ℝ) : ℂ)
  have hf : Measurable f := Complex.measurable_ofReal.comp (measurable_id.sub measurable_const)
  have hTGraph : Graph A.operator u (T u) := by
    rw [show A.operator = everywhere T from boundedSpectrum_operator T hT, everywhereGraph]
  have hShift : Graph (A.mult f) u (T u - b • u) := by
    simpa only [f, sub_eq_add_neg, neg_smul] using
      (shiftGraph A (-b) u (T u)).mpr hTGraph
  have hProj : Graph (A.mult (ind U)) v u := by
    simpa only [boundedInd A hU] using graphBounded A (indBB hU) v
  have hProd := (graphProduct (indBB hU).1 hf hProj).mp hShift
  have hMeas := hf.mul (indBB hU).1
  let := A.finite v
  have hInt := ((graphSpectral A hMeas).mp hProd).1.integrable one_le_two
  rw [graphDiag A hMeas hProd, ← RCLike.re_eq_complex_re, ← integral_re hInt]
  congr 1
  ext e
  by_cases he : e ∈ U <;> simp [ind, f, he]

/-- The shifted form is nonpositive on the lower spectral piece and
nonnegative on its complement. Each one-sided error is controlled by
the norm of the opposite piece of the input vector. -/
theorem newton_block_form {H : Hilbert} (T : Op H) (hT : IsSelfAdjoint T)
    {b : ℝ} (hb : 0 < b) (v : H.E) :
    let P := (boundedSpectrum T hT).P (Iio b)
    b * ‖v‖ ^ 2 - (‖T‖ + b) * ‖P v‖ * ‖v‖ ≤ (⟪v, T v⟫_ℂ).re ∧
      (⟪v, T v⟫_ℂ).re ≤ b * ‖v‖ ^ 2 + (‖T‖ + b) * ‖(1 - P) v‖ * ‖v‖ := by
  intro P
  let A := boundedSpectrum T hT
  let Q := 1 - P
  let D := T - (b : ℂ) • (1 : Op H)
  have hD (u : H.E) : D u = T u - b • u := by
    simp only [D, sub_apply, smul_apply, one_apply_eq_self, Complex.coe_smul]
  have hQ : Q = A.P (Ici b) := complement_upper_cut A b
  have hBelow : (⟪v, D (P v)⟫_ℂ).re ≤ 0 := by
    rw [hD, newton_block_shifted_diag T hT b measurableSet_Iio v]
    apply integral_nonpos
    intro e
    by_cases he : e ∈ Iio b
    · rw [indicator_of_mem he]
      exact sub_nonpos.mpr he.le
    · simp [he]
  have hAbove : 0 ≤ (⟪v, D (Q v)⟫_ℂ).re := by
    rw [hD, hQ, newton_block_shifted_diag T hT b measurableSet_Ici v]
    apply integral_nonneg
    intro e
    by_cases he : e ∈ Ici b
    · rw [indicator_of_mem he]
      exact sub_nonneg.mpr he
    · simp [he]
  have hNorm (u : H.E) : ‖D u‖ ≤ (‖T‖ + b) * ‖u‖ := calc
    _ = ‖T u - b • u‖ := by rw [hD]
    _ ≤ ‖T u‖ + ‖b • u‖ := norm_sub_le _ _
    _ ≤ ‖T‖ * ‖u‖ + b * ‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg hb.le]
      exact add_le_add (T.le_opNorm u) le_rfl
    _ = _ := (add_mul _ _ _).symm
  have hError (u : H.E) : |(⟪v, D u⟫_ℂ).re| ≤ (‖T‖ + b) * ‖u‖ * ‖v‖ := calc
    _ ≤ ‖⟪v, D u⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖v‖ * ‖D u‖ := norm_inner_le_norm _ _
    _ ≤ _ := by
      rw [mul_comm _ ‖v‖]
      exact mul_le_mul_of_nonneg_left (hNorm u) (norm_nonneg _)
  have hVec : P v + Q v = v := by
    change P v + (1 - P) v = v
    rw [sub_apply, one_apply_eq_self, add_comm, sub_add_cancel]
  have hSplit : (⟪v, D v⟫_ℂ).re =
      (⟪v, D (P v)⟫_ℂ).re + (⟪v, D (Q v)⟫_ℂ).re := by
    rw [← Complex.add_re, ← inner_add_right, ← map_add, hVec]
  have hShift : (⟪v, D v⟫_ℂ).re = (⟪v, T v⟫_ℂ).re - b * ‖v‖ ^ 2 := by
    rw [hD, inner_sub_right, Complex.sub_re, ← Complex.coe_smul, inner_smul_right,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [hShift] at hSplit
  have hLo := (abs_le.mp (hError (P v))).1
  have hHi := (abs_le.mp (hError (Q v))).2
  change b * ‖v‖ ^ 2 - (‖T‖ + b) * ‖P v‖ * ‖v‖ ≤ (⟪v, T v⟫_ℂ).re ∧
    (⟪v, T v⟫_ℂ).re ≤ b * ‖v‖ ^ 2 + (‖T‖ + b) * ‖Q v‖ * ‖v‖
  exact ⟨by linarith only [hSplit, hLo, hAbove], by linarith only [hSplit, hHi, hBelow]⟩

end QG.Scalar.Fields
