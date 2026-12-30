import QG.Scalar.Fields.SplitStress.LabSplitShift
import QG.Scalar.Fields.SplitStress.LabSplitFourier
import QG.Boson.LabelShift

/-! The resolved laboratory axes in the real frame of the white shift. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson
open private labSplitYNumerator from QG.Scalar.Fields.SplitStress.LabSplitFourier

set_option autoImplicit false

/-- Only the time axis contributes to the white shift. Its coefficient
has the same sign as the ordinary leg and twice its magnitude. -/
theorem labSplitWhiteShift (c : Constants) (h : Mat3) (u : Test) (j : Index) :
    ∀ᵐ k ∂volume, ∀ i : Component,
      frameRep (shift (amplitude c.hbar (labSplitAxes c h u j))) k i =
        (if j = 0 then 2 * labSplitY c h j k i else 0) * transform u k := by
  refine Fin.cases ?_ (fun a => ?_) j
  · filter_upwards [white_shift_rep c.quantum (labSplitAxes c h u 0),
      Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hShift hk
    intro i
    have hh := c.quantum
    have hkPos : 0 < ‖k‖ := norm_pos_iff.mpr hk
    have hp : 0 < 2 * c.hbar * ‖k‖ := by positivity
    have hDen : (Real.sqrt (2 * c.hbar * ‖k‖) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hp).ne'
    have hFactor : (Real.sqrt (c.hbar * ‖k‖ / 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'
    have hHalf : Real.sqrt (c.hbar * ‖k‖ / 2) = Real.sqrt (2 * c.hbar * ‖k‖) / 2 := by
      rw [show c.hbar * ‖k‖ / 2 = 2 * c.hbar * ‖k‖ / 2 ^ 2 by ring,
        Real.sqrt_div hp.le, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    apply mul_left_cancel₀ hFactor
    have hComponent := congrFun hShift i
    rw [white, labSplitAxes_time_commutingShift] at hComponent
    rw [hComponent, ite_eq_left (rfl : (0 : Index) = 0)]
    rcases i with ij | a
    · simp [sc, labSplitY]
    · cases a
      simp only [sc, ite_true, labSplitY, Sum.elim_inr, labSplitYNumerator, Fin.cases_zero,
        hHalf, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul]
      generalize (Real.sqrt (2 * c.hbar * ‖k‖) : ℂ) = den at hDen ⊢
      field_simp [hDen]
  · rw [shift_zero_of_commuting c.quantum (labSplitAxes_spatial_commutingShift c h u a)]
    filter_upwards [realFrame_rep_zero] with k hk
    intro i
    simp [hk, Fin.succ_ne_zero]

/-- The bump formula separates the real-frame coefficient, the centre
phase, and the fixed Fourier profile at the stage momentum. -/
theorem labSplitBumpWhiteShift (c : Constants) (h : Mat3) (R : Smoothing) (n : ℕ)
    (r : Space3) (j : Index) :
    ∀ᵐ k ∂volume, ∀ i : Component,
      frameRep (shift (amplitude c.hbar (labSplitAxes c h (labSplitBump R n r) j))) k i =
        ((if j = 0 then 2 * labSplitY c h j k i else 0) * labSplitTranslationPhase k r) *
          transform R.u (((n + 1 : ℝ)⁻¹) • k) := by
  filter_upwards [labSplitWhiteShift c h (labSplitBump R n r) j] with k hk
  intro i
  rw [hk i, labSplitBump_transform, mul_assoc]

/-- The white-shift coefficient has a uniform square-root momentum bound
on the positive-definite metrics in the entrywise tolerance. -/
theorem labSplitWhiteShift_coeff_norm_le (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ h : Mat3, h.PosDef →
      (∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16) →
      ∀ (j : Index) (k : Space3) (i : Component),
        ‖if j = 0 then 2 * labSplitY c h j k i else 0‖ ≤ C * Real.sqrt ‖k‖ := by
  obtain ⟨C, hC, hPrice⟩ := labSplitY_norm_le c
  refine ⟨2 * C, by positivity, fun h hh hClose j k i => ?_⟩
  by_cases hj : j = 0
  · rw [ite_eq_left hj, norm_mul, Complex.norm_ofNat, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hPrice h hh hClose j k i) (by norm_num)
  · rw [ite_eq_right hj, norm_zero]
    positivity

/-- The square-root momentum bound remains uniform after inserting a
translated stage bump. -/
theorem labSplitBumpWhiteShift_norm_le (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ (R : Smoothing) (h : Mat3), h.PosDef →
      (∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16) →
      ∀ (n : ℕ) (r : Space3) (j : Index), ∀ᵐ k ∂volume, ∀ i : Component,
        ‖frameRep (shift (amplitude c.hbar (labSplitAxes c h (labSplitBump R n r) j))) k i‖ ≤
          C * Real.sqrt ‖k‖ := by
  obtain ⟨C, hC, hPrice⟩ := labSplitWhiteShift_coeff_norm_le c
  have hNorm : 0 ≤ labSplitFourierNormalization := by
    unfold labSplitFourierNormalization
    positivity
  refine ⟨C * labSplitFourierNormalization, mul_nonneg hC hNorm, ?_⟩
  intro R h hh hClose n r j
  filter_upwards [labSplitWhiteShift c h (labSplitBump R n r) j] with k hk
  intro i
  rw [hk i, norm_mul]
  calc
    _ ≤ (C * Real.sqrt ‖k‖) * labSplitFourierNormalization :=
      mul_le_mul (hPrice h hh hClose j k i) (labSplitBump_transform_norm_le R n r k)
        (norm_nonneg _) (mul_nonneg hC (Real.sqrt_nonneg _))
    _ = _ := by ring

end QG.Scalar.Fields
