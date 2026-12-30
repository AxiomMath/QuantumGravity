import QG.Scalar.BlackHoles.Barriers.RadialWaves.Plane

/-! The radial current on the whole tortoise line (Volume IV, exterior transfer). -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped Topology ComplexConjugate

namespace QG.Scalar.Barriers

variable {χ : Wave} {V : ℝ → ℝ} {z : ℝ}

/-- For a real potential both terms in the derivative of the product are real.
No differentiability of the potential is needed. -/
theorem current_const (hχ : ContDiff ℝ 2 χ)
    (heq : ∀ u, -iteratedDeriv 2 χ u + V u * χ u = (z : ℂ)^2 * χ u)
    (u v : ℝ) : (conj (χ u) * deriv χ u).im = (conj (χ v) * deriv χ v).im := by
  have dχ := hχ.differentiable (by decide)
  have ddχ := (hχ.deriv' (n := 1)).differentiable one_ne_zero
  have hzero (t : ℝ) : HasDerivAt (fun x => (conj (χ x) * deriv χ x).im) 0 t := by
    have hc : HasDerivAt (fun x => conj (χ x)) (conj (deriv χ t)) t :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (dχ t).hasDerivAt
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hc.mul (ddχ t).hasDerivAt)
    have he : deriv (deriv χ) t = ((V t : ℂ) - (z : ℂ)^2) * χ t := by
      have h' := heq t
      rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h'
      linear_combination -h'
    have hreal : (conj (deriv χ t) * deriv χ t + conj (χ t) * deriv (deriv χ) t).im = 0 := by
      rw [he, mul_left_comm (conj (χ t)), Complex.conj_mul', Complex.conj_mul']
      simp [pow_two]
    rw [← hreal]
    exact h
  exact is_const_of_deriv_eq_zero (fun t => (hzero t).differentiableAt)
    (fun t => (hzero t).deriv) u v

/-- With the unit incoming wave, the current is the frequency at every point. -/
theorem current_eq (hχ : ContDiff ℝ 2 χ)
    (heq : ∀ u, -iteratedDeriv 2 χ u + V u * χ u = (z : ℂ)^2 * χ u)
    (hin : asymptote χ z atBot 1 0) (u : ℝ) :
    (conj (χ u) * deriv χ u).im = z := by
  have h := current_limit (hχ.differentiable (by decide)) hin
  simp only [norm_one, one_pow, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero, mul_one] at h
  exact tendsto_nhds_unique (tendsto_const_nhds.congr'
    (Eventually.of_forall (current_const hχ heq u))) h

/-- Conservation between the two asymptotic ends, prior to constructing a Jost record. -/
theorem flux {A B : ℂ} (hz : 0 < z) (hχ : ContDiff ℝ 2 χ)
    (heq : ∀ u, -iteratedDeriv 2 χ u + V u * χ u = (z : ℂ)^2 * χ u)
    (hin : asymptote χ z atBot 1 0) (hout : asymptote χ z atTop A B) :
    ‖A‖^2 - ‖B‖^2 = 1 := by
  have h := current_limit (hχ.differentiable (by decide)) hout
  simp_rw [current_eq hχ heq hin] at h
  apply mul_left_cancel₀ hz.ne'
  rw [mul_one]
  exact tendsto_nhds_unique h tendsto_const_nhds

end QG.Scalar.Barriers
