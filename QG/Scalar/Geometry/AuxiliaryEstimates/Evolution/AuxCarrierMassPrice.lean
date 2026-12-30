import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierConfigurationPrices

/-! The inverse time-block multiplier price uses the actual shifted
configuration gradients. It does not charge the carrier frequency itself. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem bracket_le_one_add_sum_coordinate (x : Space3) :
    bracket x ≤ 1 + ∑ i : Axis, |x i| := by
  have h₀ : bracket x ≤ 1 + ‖x‖ := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [norm_nonneg x]⟩
  have h₁ : ‖x‖ ≤ ∑ i : Axis, |x i| := by
    conv_lhs => rw [← QG.Geometry.axis_sum x]
    refine (norm_sum_le _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [norm_smul]
    have hs : ‖axis i‖ = 1 := by simp [axis]
    rw [hs, mul_one, Real.norm_eq_abs]
  exact h₀.trans (add_le_add le_rfl h₁)

/-- The divided-norm multiplier cost can be bounded by the rescaled
Fourier L¹ prices of the coefficient and its three physical gradients. -/
theorem carrierDividedCoefficientPrice_le_gradient (ε Q : ℝ) (m : ℕ) (a : CylinderL1) :
    let R (f : PhaseFrequency → ℂ) :=
      eLpNorm (cylinderRescaledMode ε m (fun l k => f (l,k))) 1 phaseFrequencyMeasure
    carrierDividedCoefficientPrice ε Q m a ≤ ENNReal.ofReal (3 * (2 : ℝ)^m) *
      (R a + ∑ i : Axis, R (cylinderDerivativeDensity Q i a)) := by
  let F (p : PhaseFrequency) := cylinderRescaledMode ε m (fun l k => a (l,k)) p
  let D (i : Axis) (p : PhaseFrequency) :=
    cylinderRescaledMode ε m (fun l k => cylinderDerivativeDensity Q i a (l,k)) p
  let A (p : PhaseFrequency) := bracket (shiftedFrequency Q p.1 p.2)
  have ha : Measurable (⇑a : PhaseFrequency → ℂ) := (Lp.stronglyMeasurable a).measurable
  have hF : Measurable F := cylinderRescaledMode_measurable ε m
    fun l => ha.comp (measurable_const.prodMk measurable_id)
  have hD (i : Axis) : Measurable (D i) := cylinderRescaledMode_measurable ε m
    fun l => (cylinderDerivativeDensity_measurable Q i ha).comp (measurable_const.prodMk measurable_id)
  have hA : Measurable (fun p => (A p : ℂ)) := by
    apply measurable_from_prod_countable_right
    intro l
    unfold A bracket shiftedFrequency
    exact (show Continuous (fun k : Space3 =>
      (√(1 + ‖k + (Q * (l : ℝ)) • axis 2‖ ^ 2) : ℂ)) by fun_prop).measurable
  have hB : Measurable (fun p => (A p : ℂ) * F p) := hA.mul hF
  have hpoint (p : PhaseFrequency) :
      ‖(A p : ℂ) * F p‖ ≤ ‖F p‖ + ∑ i : Axis, ‖D i p‖ := by
    let x := shiftedFrequency Q p.1 p.2
    have hx : 0 ≤ A p := (QG.Geometry.bracket_pos x).le
    have hd (i : Axis) : ‖D i p‖ = |x i| * ‖F p‖ := by
      have he : D i p = auxModeMultiplier Q i p.1 p.2 * F p := by
        simp only [D, F, cylinderRescaledMode, cylinderDerivativeDensity]
        ring
      rw [he, norm_mul, auxModeMultiplier_eq_shifted, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx]
    simp_rw [hd]
    rw [← Finset.sum_mul, ← one_add_mul]
    exact mul_le_mul_of_nonneg_right (bracket_le_one_add_sum_coordinate x) (norm_nonneg _)
  unfold carrierDividedCoefficientPrice
  dsimp only
  apply mul_le_mul_right
  change eLpNorm (fun p => (A p : ℂ) * F p) 1 phaseFrequencyMeasure ≤
    eLpNorm F 1 phaseFrequencyMeasure + ∑ i : Axis, eLpNorm (D i) 1 phaseFrequencyMeasure
  rw [eLpNorm_one_eq_lintegral_enorm hB.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_enorm hF.aestronglyMeasurable]
  simp_rw [eLpNorm_one_eq_lintegral_enorm (hD _).aestronglyMeasurable]
  rw [← lintegral_finsetSum _ (fun i _ => (hD i).enorm),
    ← lintegral_add_left hF.enorm]
  apply lintegral_mono
  intro p
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg (D i p)),
    ← ENNReal.ofReal_add (norm_nonneg _) (Finset.sum_nonneg fun i _ => norm_nonneg (D i p))]
  exact ENNReal.ofReal_le_ofReal (hpoint p)

/-- Small divided price implies small ordinary Fourier L¹ norm for the
same coefficient, so the two inverse-block hypotheses use one bound. -/
theorem enorm_le_carrierDividedCoefficientPrice (ε Q : ℝ) (m : ℕ) (a : CylinderL1) :
    ‖a‖ₑ ≤ carrierDividedCoefficientPrice ε Q m a := by
  let F (p : PhaseFrequency) := cylinderRescaledMode ε m (fun l k => a (l,k)) p
  let A (p : PhaseFrequency) := bracket (shiftedFrequency Q p.1 p.2)
  have ha : Measurable (⇑a : PhaseFrequency → ℂ) := (Lp.stronglyMeasurable a).measurable
  have h₁ : eLpNorm (⇑a : PhaseFrequency → ℂ) 1 phaseFrequencyMeasure ≤
      eLpNorm (fun p => (A p : ℂ) * F p) 1 phaseFrequencyMeasure := by
    apply eLpNorm_mono ha.aestronglyMeasurable
    intro p
    have hA : 1 ≤ A p := QG.Geometry.one_le_bracket _
    have hF : 1 ≤ (1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2)^m :=
      one_le_pow₀ (by nlinarith only [sq_nonneg (p.1 : ℝ), mul_nonneg (sq_nonneg ε) (sq_nonneg ‖p.2‖)])
    simp only [norm_mul, F, cylinderRescaledMode, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans hA), Real.norm_of_nonneg (zero_le_one.trans hF)]
    exact (le_mul_of_one_le_left (norm_nonneg _) hF).trans
      (le_mul_of_one_le_left (by positivity) hA)
  rw [← Lp.enorm_def] at h₁
  refine h₁.trans ?_
  change _ ≤ ENNReal.ofReal (3 * (2 : ℝ)^m) * _
  conv_lhs => rw [← one_mul (eLpNorm (fun p => (A p : ℂ) * F p) 1 phaseFrequencyMeasure)]
  apply mul_le_mul' _ le_rfl
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have hm : 1 ≤ (2 : ℝ)^m := one_le_pow₀ (by norm_num)
  linarith

end QG.Scalar.Geometry.AuxiliaryPrice
