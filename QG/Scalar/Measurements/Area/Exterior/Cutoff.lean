import QG.Scalar.Measurements.Area.Exterior.Remainder

/-! Compact, mean-zero radial densities agreeing with the desired test on
the support of every measured offset. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Measurements.Area.Exterior

private def oneSidedBump (R x : ℝ) : ℝ := (Ioc R (R+1)).indicator (fun _ => 1) x

private def outerBump (R x : ℝ) : ℝ := (oneSidedBump R x + oneSidedBump R (-x))/2

private theorem oneSidedBump_integrable (R : ℝ) : Integrable (oneSidedBump R) :=
  integrable_indicator_iff measurableSet_Ioc |>.mpr (integrableOn_const (by simp))

private theorem integral_reflect (f : ℝ → ℝ) : (∫ x, f (-x)) = ∫ x, f x :=
  (Measure.measurePreserving_neg volume).integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding f

private theorem outerBump_integrable (R : ℝ) : Integrable (outerBump R) :=
  ((oneSidedBump_integrable R).add (oneSidedBump_integrable R).comp_neg).div_const 2

private theorem outerBump_integral (R : ℝ) : (∫ x, outerBump R x) = 1 := by
  have hI : (∫ x, oneSidedBump R x) = 1 := by
    unfold oneSidedBump
    rw [integral_indicator measurableSet_Ioc]
    simp [Measure.real]
  unfold outerBump
  rw [integral_div, integral_add (oneSidedBump_integrable R) (oneSidedBump_integrable R).comp_neg,
    integral_reflect, hI]
  norm_num

private theorem outerBump_zero (R : ℝ) {x : ℝ} (hx : |x| ≤ R) : outerBump R x = 0 := by
  rw [abs_le] at hx
  have h₁ : x ∉ Ioc R (R+1) := fun h => (not_lt_of_ge hx.2) h.1
  have h₂ : -x ∉ Ioc R (R+1) := fun h => (not_lt_of_ge (neg_le.mp hx.1)) h.1
  simp [outerBump, oneSidedBump, h₁, h₂]

private theorem outerBump_zero_of_gt (R : ℝ) (hR : 0 ≤ R)
    {x : ℝ} (hx : R+1 < |x|) : outerBump R x = 0 := by
  have h₁ : x ∉ Ioc R (R+1) := by
    intro h
    rw [abs_of_nonneg (hR.trans h.1.le)] at hx
    exact (not_lt_of_ge h.2) hx
  have h₂ : -x ∉ Ioc R (R+1) := by
    intro h
    rw [← abs_neg x, abs_of_nonneg (hR.trans h.1.le)] at hx
    exact (not_lt_of_ge h.2) hx
  simp [outerBump, oneSidedBump, h₁, h₂]

private theorem outerBump_even (R : ℝ) (x : ℝ) : outerBump R (-x) = outerBump R x := by
  simp [outerBump, add_comm]

private theorem norm_outerBump_le (R x : ℝ) : ‖outerBump R x‖ ≤ 1 := by
  have h (x : ℝ) : ‖oneSidedBump R x‖ ≤ 1 := by
    by_cases hx : x ∈ Ioc R (R+1) <;> simp [oneSidedBump, hx]
  rw [outerBump, norm_div, show ‖(2 : ℝ)‖ = 2 by norm_num]
  calc
    _ ≤ (‖oneSidedBump R x‖+‖oneSidedBump R (-x)‖)/2 :=
      div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ ≤ _ := by linarith [h x, h (-x)]

private def interiorPiece (R : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := (Icc (-R) R).indicator f

/-- Preserve the chosen density on the measured interval, and compensate its
mean using a fixed even function supported outside that interval. -/
def compactCorrection (R : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  interiorPiece R f x - (∫ y, interiorPiece R f y) * outerBump R x

theorem compactCorrection_eqOn (R : ℝ) (f : ℝ → ℝ) :
    EqOn (compactCorrection R f) f (Icc (-R) R) := by
  intro x hx
  have h := abs_le.mpr hx
  simp [compactCorrection, interiorPiece, indicator_of_mem hx, outerBump_zero R h]

theorem compactCorrection_zero_outside {R : ℝ} (hR : 0 ≤ R) (f : ℝ → ℝ)
    {x : ℝ} (hx : R+1 < |x|) : compactCorrection R f x = 0 := by
  have hI : x ∉ Icc (-R) R := fun h => (not_lt_of_ge (abs_le.mpr h)) (by linarith)
  simp [compactCorrection, interiorPiece, hI, outerBump_zero_of_gt R hR hx]

private theorem interiorPiece_integrable {R M : ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (hM : ∀ x, |x| ≤ R → ‖f x‖ ≤ M) : Integrable (interiorPiece R f) := by
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  have hC : IntegrableOn (fun _ : ℝ => M) (Icc (-R) R) := integrableOn_const (by simp)
  refine hC.mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hM x (abs_le.mpr hx)

theorem compactCorrection_integrable {R M : ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (hM : ∀ x, |x| ≤ R → ‖f x‖ ≤ M) :
    Integrable (compactCorrection R f) :=
  (interiorPiece_integrable hf hM).sub ((outerBump_integrable R).const_mul _)

theorem compactCorrection_mean_zero {R M : ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (hM : ∀ x, |x| ≤ R → ‖f x‖ ≤ M) :
    (∫ x, compactCorrection R f x) = 0 := by
  unfold compactCorrection
  rw [integral_sub (interiorPiece_integrable hf hM) ((outerBump_integrable R).const_mul _),
    integral_const_mul, outerBump_integral, mul_one, sub_self]

theorem compactCorrection_bound {R M : ℝ} (hR : 0 ≤ R) (hM₀ : 0 ≤ M)
    {f : ℝ → ℝ} (hM : ∀ x, |x| ≤ R → ‖f x‖ ≤ M) (x : ℝ) :
    ‖compactCorrection R f x‖ ≤ (1+2*R)*M := by
  have hI (y : ℝ) : ‖interiorPiece R f y‖ ≤ M := by
    by_cases h : y ∈ Icc (-R) R
    · simpa [interiorPiece, indicator_of_mem h] using hM y (abs_le.mpr h)
    · simp [interiorPiece, h, hM₀]
  have hA : ‖∫ y, interiorPiece R f y‖ ≤ 2*R*M := by
    unfold interiorPiece
    rw [integral_indicator measurableSet_Icc]
    have hB : IntegrableOn (fun _ : ℝ => M) (Icc (-R) R) := integrableOn_const (by simp)
    refine (norm_integral_le_of_norm_le hB ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact hM y (abs_le.mpr hy)
    · simp [Measure.real, Real.volume_Icc, sub_neg_eq_add, hR, ← two_mul, mul_comm]
  calc
    _ ≤ ‖interiorPiece R f x‖ + ‖(∫ y, interiorPiece R f y)*outerBump R x‖ := norm_sub_le _ _
    _ ≤ M + (2*R*M)*1 := by
      rw [norm_mul]
      exact add_le_add (hI x) (mul_le_mul hA (norm_outerBump_le R x) (norm_nonneg _)
        (by positivity))
    _ = _ := by ring

end QG.Scalar.Measurements.Area.Exterior
