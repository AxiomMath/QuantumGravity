import QG.Scalar.Fields.Probes.Moments.ResponseClassical

/-! Second derivatives of the fitted phase response at moving arguments. -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel
open private cis_comp_hasDerivAt from QG.Scalar.Fields.Probes.Moments.ResponseClassical

set_option autoImplicit false

/-- The second derivative of a complex phase with a real argument. -/
theorem cis_comp_iteratedDeriv_two {p : ℝ → ℝ} {t : ℝ} (hp : ContDiffAt ℝ 2 p t) :
    iteratedDeriv 2 (fun r => cis (p r)) t =
      cis (p t) * (Complex.I * (↑(iteratedDeriv 2 p t) : ℂ) - (↑(deriv p t) : ℂ) ^ 2) := by
  have hNear : deriv (fun r => cis (p r)) =ᶠ[𝓝 t]
      fun r => cis (p r) * (Complex.I * (↑(deriv p r) : ℂ)) := by
    filter_upwards [hp.eventually (by simp)] with r hr
    exact (cis_comp_hasDerivAt (hr.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hFirst := hp.differentiableAt (by norm_num)
  have hSecond : DifferentiableAt ℝ (deriv p) t :=
    (hp.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hProduct := ((cis_comp_hasDerivAt hFirst.hasDerivAt).mul
    (hSecond.hasDerivAt.ofReal_comp.const_mul Complex.I)).deriv
  change deriv (fun r => cis (p r) * (Complex.I * (↑(deriv p r) : ℂ))) t = _ at hProduct
  simp only [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  rw [hNear.deriv_eq, hProduct]
  linear_combination (cis (p t) * (↑(deriv p t) : ℂ) ^ 2) * Complex.I_mul_I

/-- Convergence of the phases and their first two derivatives gives
convergence of the second derivative of the fitted response. -/
theorem response_phase_second {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (s : TestsAtMarks) {p : ℕ → ℝ → ℝ} {x₀ : ℕ → ℝ}
    (hSmooth : ∀ᶠ n in atTop, ContDiffAt ℝ 2 (p n) (x₀ n))
    (hPhase : Tendsto (fun n => p n (x₀ n)) atTop (𝓝 0))
    (hFirst : Tendsto (fun n => deriv (p n) (x₀ n)) atTop
      (𝓝 (deriv (classicalResponsePhase e s) 0)))
    (hSecond : Tendsto (fun n => iteratedDeriv 2 (p n) (x₀ n)) atTop
      (𝓝 (iteratedDeriv 2 (classicalResponsePhase e s) 0))) :
    Tendsto (fun n => iteratedDeriv 2 (fun r => cis (p n r)) (x₀ n)) atTop
      (𝓝 (iteratedDeriv 2 (Canonical.classicalResponse e s) 0)) := by
  have hCis : Continuous cis := by unfold cis; fun_prop
  have hFirstC := (Complex.continuous_ofReal.tendsto _).comp hFirst
  have hSecondC := (Complex.continuous_ofReal.tendsto _).comp hSecond
  have hLimit := ((hCis.tendsto 0).comp hPhase).mul
    ((hSecondC.const_mul Complex.I).sub (hFirstC.pow 2))
  have hTarget : iteratedDeriv 2 (Canonical.classicalResponse e s) 0 =
      cis 0 * (Complex.I * (↑(iteratedDeriv 2 (classicalResponsePhase e s) 0) : ℂ) -
        (↑(deriv (classicalResponsePhase e s) 0) : ℂ) ^ 2) := by
    change iteratedDeriv 2 (fun r => cis (classicalResponsePhase e s r)) 0 = _
    rw [cis_comp_iteratedDeriv_two ((classicalResponsePhase_contDiffAt e s).of_le (by simp)),
      classicalResponsePhase_zero e s]
  rw [hTarget]
  apply hLimit.congr'
  filter_upwards [hSmooth] with n hn
  exact (cis_comp_iteratedDeriv_two hn).symm

end QG.Scalar.Fields
