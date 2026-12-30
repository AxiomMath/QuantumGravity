import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialGuardCoefficient

noncomputable section
open MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel

theorem trialLocalizedGuardCoeff_measurable (c : Constants) (β : ℝ)
    {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθ : Measurable θ) (hθ' : Measurable θ')
    (d e : Spins 3) :
    Measurable (fun z : Shell 3 × Shell 3 => trialLocalizedGuardCoeff c β g θ θ' z.1 z.2 d e) := by
  have hk (i : Fin 3) : Measurable (fun z : Shell 3 × Shell 3 => z.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hl (i : Fin 3) : Measurable (fun z : Shell 3 × Shell 3 => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have h₀ : Measurable (fun z : Shell 3 × Shell 3 =>
      if d 0 = e 0 then θ (z.1 0) * θ (z.2 0) else 0) := by
    by_cases hh : d 0 = e 0
    · simp only [ite_eq_left hh]
      exact (hθ.comp (hk 0)).mul (hθ.comp (hl 0))
    · simpa only [ite_eq_right hh] using measurable_const (a := (0 : ℝ))
  have h₁ (i : Fin 3) : Measurable (fun z : Shell 3 × Shell 3 =>
      trialLocalizedGram g θ θ' (z.1 i) (z.2 i) (d i) (e i)) :=
    (trialLocalizedGram_measurable hg hθ hθ' (d i) (e i)).comp
      (f := fun z : Shell 3 × Shell 3 => (z.1 i,z.2 i)) ((hk i).prodMk (hl i))
  have hs (i : Fin 3) : Measurable (fun z : Shell 3 × Shell 3 =>
      Real.sqrt (c.hbar * ‖z.1 i‖) * Real.sqrt (c.hbar * ‖z.2 i‖)) :=
    (Real.continuous_sqrt.measurable.comp ((hk i).norm.const_mul c.hbar)).mul
      (Real.continuous_sqrt.measurable.comp ((hl i).norm.const_mul c.hbar))
  unfold trialLocalizedGuardCoeff
  apply Measurable.mul
  · apply Measurable.mul
    · apply Measurable.mul
      · exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp h₀)
      · exact h₁ 1
    · exact h₁ 2
  · exact Complex.continuous_ofReal.measurable.comp (Finset.measurable_prod _ fun i _ => hs i)

end QG.Scalar.Scattering
