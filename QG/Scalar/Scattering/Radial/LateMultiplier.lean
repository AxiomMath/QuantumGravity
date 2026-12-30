import QG.Scalar.Scattering.Radial.RadialMultiplierDecay
noncomputable section
open Filter MeasureTheory Set FourierTransform
open scoped Topology FourierTransform SchwartzMap ContDiff
namespace QG.Scalar.Scattering
open QG.Canonical.LogMass


open private cutoffSchwartz cutoffSine hasDerivAt_cutoffSine radialMultiplier_cutoffSine
  from QG.Scalar.Scattering.Radial.RadialMultiplierDecay

/-- The multiplier and its radial derivative weighted by the radius are
uniformly bounded for signed widths and times. -/
theorem late_multiplier (ϑ : Cutoff) :
    ∃ C ≥ (0 : ℝ), ∀ w t : ℝ, ContDiff ℝ 1 (fun r : ℝ => radialMultiplier ϑ w (t*r)) ∧
      ∀ r : ℝ, ‖radialMultiplier ϑ w (t*r)‖ ≤ C ∧
        |r| * ‖deriv (fun s => radialMultiplier ϑ w (t*s)) r‖ ≤ C := by
  let G := (𝓕 (cutoffSchwartz ϑ) : 𝓢(ℝ, ℂ))
  obtain ⟨D, _, hDecay⟩ := G.decay 1 0
  have hBound (s : ℝ) : |s| * ‖G s‖ ≤ D := by
    simpa only [norm_iteratedFDeriv_zero, pow_one, Real.norm_eq_abs] using hDecay s
  have hSymbol (w t : ℝ) : (fun r : ℝ => radialMultiplier ϑ w (t*r)) =
      (fun r : ℝ => ((-2 / Real.pi * cutoffSine ϑ (w*(t*r)) : ℝ) : ℂ) * Complex.I) := by
    funext r
    have hScale : radialMultiplier ϑ w (t*r) = radialMultiplier ϑ 1 (w*(t*r)) := by
      simp only [radialMultiplier, one_mul]
    rw [hScale, radialMultiplier_cutoffSine]
  have hDerivative (w t r : ℝ) :
      HasDerivAt (fun s : ℝ => radialMultiplier ϑ w (t*s))
        (((-2 * (G (w*(t*r))).re * (w*t) : ℝ) : ℂ) * Complex.I) r := by
    have hLin : HasDerivAt (fun s : ℝ => w*(t*s)) (w*t) r := by
      simpa only [mul_one] using ((hasDerivAt_id' r).const_mul t).const_mul w
    have hSine := (hasDerivAt_cutoffSine ϑ (w*(t*r))).comp r hLin
    have hScaled : HasDerivAt (fun s : ℝ => (-2 / Real.pi)*cutoffSine ϑ (w*(t*s)))
        (-2 * (G (w*(t*r))).re * (w*t)) r := by
      refine (hSine.const_mul (-2 / Real.pi)).congr_deriv ?_
      change (-2 / Real.pi) * (Real.pi * (G (w*(t*r))).re * (w*t)) = _
      field_simp [Real.pi_ne_zero]
    rw [hSymbol w t]
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hScaled).mul_const Complex.I
  refine ⟨max (radialMultiplierBound ϑ) (2 * D),
    (radialMultiplierBound_nonneg ϑ).trans (le_max_left _ _), fun w t => ⟨?_, ?_⟩⟩
  · refine contDiff_one_iff_deriv.mpr ⟨fun r => (hDerivative w t r).differentiableAt, ?_⟩
    rw [show deriv (fun r : ℝ => radialMultiplier ϑ w (t*r)) =
        (fun r : ℝ => (((-2 * (G (w*(t*r))).re * (w*t) : ℝ) : ℂ) * Complex.I)) from
      funext fun r => (hDerivative w t r).deriv]
    have hReal : Continuous (fun r : ℝ => (G (w*(t*r))).re) :=
      Complex.continuous_re.comp (G.continuous.comp (by fun_prop))
    exact (Complex.continuous_ofReal.comp ((hReal.const_mul (-2)).mul_const (w*t))).mul
      continuous_const
  · intro r
    refine ⟨(norm_radialMultiplier_le ϑ w (t*r)).trans (le_max_left _ _), ?_⟩
    rw [(hDerivative w t r).deriv, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    calc
      _ = 2 * (|w*(t*r)| * |(G (w*(t*r))).re|) := by
        simp only [abs_mul, abs_neg, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
        ring
      _ ≤ 2 * D := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)).trans
          (hBound _)) (by norm_num)
      _ ≤ max (radialMultiplierBound ϑ) (2 * D) := le_max_right _ _

end QG.Scalar.Scattering
