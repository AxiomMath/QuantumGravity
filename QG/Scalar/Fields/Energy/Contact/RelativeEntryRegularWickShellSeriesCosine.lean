import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Two integrations by parts for a cosine coefficient on a unit interval. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

private def wickShellCosine (n : ℕ) (x : ℝ) : ℂ :=
  Real.cos ((n : ℝ) * Real.pi * x)

private def wickShellSine (n : ℕ) (x : ℝ) : ℂ :=
  Real.sin ((n : ℝ) * Real.pi * x)

private theorem wickShellSine_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (wickShellSine n)
      (((n : ℝ) * Real.pi : ℝ) * wickShellCosine n x) x := by
  have hl := (hasDerivAt_id x).const_mul ((n : ℝ) * Real.pi)
  have hc : HasDerivAt (fun y : ℝ => (Real.sin ((n : ℝ) * Real.pi * y) : ℂ))
      (↑(Real.cos ((n : ℝ) * Real.pi * x) * ((n : ℝ) * Real.pi)) : ℂ) x := by
    simpa only [Function.comp_apply, id_eq, mul_one] using
      ((Real.hasDerivAt_sin ((n : ℝ) * Real.pi * x)).comp x hl).ofReal_comp
  have h : (↑(Real.cos ((n : ℝ) * Real.pi * x) * ((n : ℝ) * Real.pi)) : ℂ) =
      (((n : ℝ) * Real.pi : ℝ) : ℂ) * wickShellCosine n x := by
    simp only [wickShellCosine, Complex.ofReal_mul]
    ring
  rw [h] at hc
  exact hc

private theorem wickShellCosine_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (wickShellCosine n)
      (-(((n : ℝ) * Real.pi : ℝ) * wickShellSine n x)) x := by
  have hl := (hasDerivAt_id x).const_mul ((n : ℝ) * Real.pi)
  have hc : HasDerivAt (fun y : ℝ => (Real.cos ((n : ℝ) * Real.pi * y) : ℂ))
      (↑(-Real.sin ((n : ℝ) * Real.pi * x) * ((n : ℝ) * Real.pi)) : ℂ) x := by
    simpa only [Function.comp_apply, id_eq, mul_one] using
      ((Real.hasDerivAt_cos ((n : ℝ) * Real.pi * x)).comp x hl).ofReal_comp
  have h : (↑(-Real.sin ((n : ℝ) * Real.pi * x) * ((n : ℝ) * Real.pi)) : ℂ) =
      -((((n : ℝ) * Real.pi : ℝ) : ℂ) * wickShellSine n x) := by
    simp only [wickShellSine, Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  rw [h] at hc
  exact hc

/-- The raw cosine coefficient on the unit chart. The normalized cosine
basis multiplies positive modes by `√2`. -/
def relativeEntry_wickShellCosineCoeff (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∫ x in (0 : ℝ)..1, f x * wickShellCosine n x

/-- The boundary terms are present after the second integration by parts,
even if the smooth coefficient crosses the faces of the chosen cube. -/
theorem relativeEntry_wickShellCosineCoeff_parts (f df ddf : ℝ → ℂ)
    (hf : ∀ x, HasDerivAt f (df x) x) (hdf : ∀ x, HasDerivAt df (ddf x) x)
    (hddf : Continuous ddf) (n : ℕ) :
    ((((n : ℝ) * Real.pi : ℝ) : ℂ)^2) * relativeEntry_wickShellCosineCoeff f n =
      df 1 * wickShellCosine n 1 - df 0 - relativeEntry_wickShellCosineCoeff ddf n := by
  let a : ℂ := ((n : ℝ) * Real.pi : ℝ)
  have hF : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hD : Continuous df := continuous_iff_continuousAt.mpr fun x => (hdf x).continuousAt
  have hS : Continuous (wickShellSine n) :=
    continuous_iff_continuousAt.mpr fun x => (wickShellSine_deriv n x).continuousAt
  have hC : Continuous (wickShellCosine n) :=
    continuous_iff_continuousAt.mpr fun x => (wickShellCosine_deriv n x).continuousAt
  have h₁ := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) hF.continuousOn hS.continuousOn
    (fun x _ => hf x) (fun x _ => wickShellSine_deriv n x)
    (hD.intervalIntegrable _ _) ((continuous_const.mul hC).intervalIntegrable _ _)
  have h₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) hD.continuousOn hC.continuousOn
    (fun x _ => hdf x) (fun x _ => wickShellCosine_deriv n x)
    (hddf.intervalIntegrable _ _) ((continuous_const.mul hS).neg.intervalIntegrable _ _)
  let J : ℂ := ∫ x in (0 : ℝ)..1, df x * wickShellSine n x
  change (∫ x in (0 : ℝ)..1, f x * (a * wickShellCosine n x)) = _ at h₁
  change (∫ x in (0 : ℝ)..1, df x * -(a * wickShellSine n x)) = _ at h₂
  have hI : a * relativeEntry_wickShellCosineCoeff f n = -J := by
    calc
      _ = ∫ x in (0 : ℝ)..1, f x * (a * wickShellCosine n x) := by
        unfold relativeEntry_wickShellCosineCoeff
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        funext x
        ring
      _ = _ := by
        simpa only [J, wickShellSine, mul_one, mul_zero, Real.sin_nat_mul_pi, Real.sin_zero,
          Complex.ofReal_zero, zero_sub, sub_zero] using h₁
  have hJ : -a * J =
      df 1 * wickShellCosine n 1 - df 0 - relativeEntry_wickShellCosineCoeff ddf n := by
    calc
      _ = ∫ x in (0 : ℝ)..1, df x * -(a * wickShellSine n x) := by
        unfold J
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        funext x
        ring
      _ = _ := by
        simpa only [relativeEntry_wickShellCosineCoeff, wickShellCosine,
          mul_zero, Real.cos_zero, Complex.ofReal_one, mul_one] using h₂
  change a^2 * _ = _
  rw [pow_two, mul_assoc, hI, mul_neg, ← neg_mul, hJ]

/-- A positive cosine mode has quadratic decay with an explicit price for
the two boundary derivatives and the second derivative on the chart. -/
theorem relativeEntry_wickShellCosineCoeff_bound (f df ddf : ℝ → ℂ)
    (hf : ∀ x, HasDerivAt f (df x) x) (hdf : ∀ x, HasDerivAt df (ddf x) x)
    (hddf : Continuous ddf) {M : ℝ} (hM : ∀ x ∈ Icc (0 : ℝ) 1, ‖ddf x‖ ≤ M)
    {n : ℕ} (hn : n ≠ 0) :
    ‖relativeEntry_wickShellCosineCoeff f n‖ ≤
      (‖df 1‖ + ‖df 0‖ + M) / ((n : ℝ) * Real.pi)^2 := by
  have hc (x : ℝ) : ‖wickShellCosine n x‖ ≤ 1 := by
    simpa only [wickShellCosine, Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one _
  have hInt : ‖relativeEntry_wickShellCosineCoeff ddf n‖ ≤ M := by
    unfold relativeEntry_wickShellCosineCoeff
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun x => ddf x * wickShellCosine n x) (C := M) (fun x hx => by
        rw [norm_mul]
        have hMx : ‖ddf x‖ ≤ M := hM x (Ioc_subset_Icc_self (by simpa using hx))
        exact (mul_le_of_le_one_right (norm_nonneg _) (hc x)).trans hMx)
    simpa using h
  have hEq := congrArg norm (relativeEntry_wickShellCosineCoeff_parts f df ddf hf hdf hddf n)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hEq
  have hA : 0 < ((n : ℝ) * Real.pi)^2 := sq_pos_of_pos
    (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) Real.pi_pos)
  apply (le_div_iff₀ hA).mpr
  rw [mul_comm, hEq]
  refine (norm_sub_le _ _).trans (add_le_add ?_ hInt)
  refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hc 1)

end QG.Scalar.Fields
