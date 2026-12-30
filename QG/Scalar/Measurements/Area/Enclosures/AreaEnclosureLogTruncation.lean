import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureAmplifiedNumberReduction
import QG.Spectral.Cuts

/-! Bounded logarithm truncations and their sector form estimates. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral
open scoped ENNReal Topology

namespace QG.Scalar.Laboratory.Enlargement

variable {H : Hilbert}

/-- The positive logarithm of one plus the square of the supplied amplified spectrum. -/
def amplifiedPositiveLogRoot (W : Spectrum H) : PartialOp H :=
  W.mult (fun w => (Real.sqrt (Real.log (1 + w^2)) : ℂ))

def amplifiedLogCut (m : ℕ) (w : ℝ) : ℂ :=
  (Real.sqrt (min (m : ℝ) (Real.log (1 + w^2))) : ℂ)

theorem amplifiedLogCut_continuous (m : ℕ) : Continuous (amplifiedLogCut m) := by
  have h : ∀ w : ℝ, 1 + w^2 ≠ 0 := fun w => by positivity
  exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    (continuous_const.min ((continuous_const.add (continuous_id.pow 2)).log h)))

private theorem positiveLog_nonneg (w : ℝ) : 0 ≤ Real.log (1 + w^2) :=
  Real.log_nonneg (by nlinarith [sq_nonneg w])

theorem amplifiedLogCut_bb (m : ℕ) : IsBoundedBorel (amplifiedLogCut m) := by
  refine ⟨(amplifiedLogCut_continuous m).measurable, Real.sqrt m, fun w => ?_⟩
  rw [amplifiedLogCut, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (min_le_left _ _)

theorem amplifiedPositiveLogRoot_measurable :
    Measurable (fun w : ℝ => (Real.sqrt (Real.log (1 + w^2)) : ℂ)) := by
  fun_prop

private theorem positiveLog_le_additive (n : ℕ) (w : ℝ) :
    Real.log (1 + w^2) ≤ Real.log 2 + n * Real.log 3 + amplifiedAdditiveFrequency n w / 2 := by
  have h₃ : 0 ≤ (n : ℝ) * Real.log 3 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  by_cases h : |w| ≤ 1
  · have hh : w^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr h
    have hl := Real.log_le_log (by positivity : 0 < 1 + w^2) (show 1 + w^2 ≤ 2 by linarith)
    have ha : 0 ≤ amplifiedAdditiveFrequency n w := le_max_left _ _
    linarith
  · have hh : 1 ≤ w^2 := (one_le_sq_iff_one_le_abs _).mpr (le_of_lt (lt_of_not_ge h))
    have hl := Real.log_le_log (by positivity : 0 < 1 + w^2)
      (show 1 + w^2 ≤ 2 * w^2 by linarith)
    rw [Real.log_mul (by norm_num) (by linarith), Real.log_pow] at hl
    have ha : 4 * Real.log w - 2 * n * Real.log 3 ≤ amplifiedAdditiveFrequency n w :=
      le_max_right _ _
    norm_num at hl
    linarith

private theorem norm_sq_sqrt_real (x : ℝ) (hx : 0 ≤ x) :
    ‖(Real.sqrt x : ℂ)‖ ^ 2 = x := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hx]

/-- The sector cost uses the supplied additive-root output and the exact
vacuum and number contributions of the original logarithm. -/
theorem amplifiedLogCut_occupation_bound (W : Spectrum H) (n m : ℕ) {v r : H.E}
    (hr : Graph (amplifiedAdditiveRoot W n) v r) :
    ‖W.bounded (amplifiedLogCut m) v‖ ^ 2 ≤
      (Real.log 2 + n * Real.log 3) * ‖v‖ ^ 2 + ‖r‖ ^ 2 / 2 := by
  let := W.finite v
  let μ := W.law v
  let a : ℝ → ℂ := fun w => (Real.sqrt (amplifiedAdditiveFrequency n w) : ℂ)
  have ha := amplifiedAdditiveRoot_symbol_measurable n
  have hri : Integrable (fun w => ‖a w‖ ^ 2) μ := (W.domain a ha v).mp hr.choose
  have hci := (W.domain _ (amplifiedLogCut_bb m).1 v).mp
    (graphBounded W (amplifiedLogCut_bb m) v).choose
  have hconst : Integrable (fun _ : ℝ => Real.log 2 + n * Real.log 3) μ := integrable_const _
  have hdiv : Integrable (fun w => ‖a w‖ ^ 2 / 2) μ := hri.div_const _
  rw [graphNorm W (amplifiedLogCut_bb m).1 (graphBounded W (amplifiedLogCut_bb m) v),
    graphNorm W ha hr]
  calc
    _ ≤ ∫ w, (Real.log 2 + n * Real.log 3) + ‖a w‖ ^ 2 / 2 ∂μ := by
      apply integral_mono hci (hconst.add hdiv)
      intro w
      change ‖amplifiedLogCut m w‖ ^ 2 ≤ (Real.log 2 + n * Real.log 3) + ‖a w‖ ^ 2 / 2
      rw [amplifiedLogCut, norm_sq_sqrt_real _
        (le_min (Nat.cast_nonneg _) (positiveLog_nonneg _)),
        show ‖a w‖ ^ 2 = amplifiedAdditiveFrequency n w from
          norm_sq_sqrt_real _ (le_max_left _ _)]
      exact (min_le_right _ _).trans (positiveLog_le_additive n w)
    _ = _ := by
      rw [integral_add hconst hdiv, integral_const, integral_div, show μ.real Set.univ = ‖v‖ ^ 2 from lawMass W v, smul_eq_mul, mul_comm (‖v‖ ^ 2)]

theorem amplifiedLogCut_tendsto (w : ℝ) :
    Tendsto (fun m : ℕ => amplifiedLogCut m w) atTop
      (𝓝 (Real.sqrt (Real.log (1 + w^2)) : ℂ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (Real.log (1 + w^2))] with m hm
  simp only [amplifiedLogCut, min_eq_right hm]

/-- The maximal logarithmic root realizes the extended spectral integral
used in the relative resolvent comparison. -/
theorem amplifiedPositiveLogRoot_lintegral (W : Spectrum H) {v z : H.E}
    (hz : Graph (amplifiedPositiveLogRoot W) v z) :
    (∫⁻ w, ENNReal.ofReal (Real.log (1 + w^2)) ∂W.law v) = ENNReal.ofReal (‖z‖ ^ 2) := by
  let f : ℝ → ℂ := fun w => (Real.sqrt (Real.log (1 + w^2)) : ℂ)
  have hf : Measurable f := amplifiedPositiveLogRoot_measurable
  have hs (w : ℝ) : ‖f w‖ ^ 2 = Real.log (1 + w^2) := norm_sq_sqrt_real _ (positiveLog_nonneg w)
  have hi : Integrable (fun w => ‖f w‖ ^ 2) (W.law v) := (W.domain f hf v).mp hz.choose
  have he := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)
  rw [graphNorm W hf hz, he]
  congr 1 with w
  rw [hs]

end QG.Scalar.Laboratory.Enlargement
