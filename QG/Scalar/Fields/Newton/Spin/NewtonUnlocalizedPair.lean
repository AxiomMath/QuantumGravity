import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearAverage

/-! Identification of the unlocalized pair with the normalized center intensity. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Scattering
open private unlocalizedPair from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearPosition
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier
open private trial_conj_cis trialTaperedAmplitude from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearAverage
open private cis_add_delay from QG.Scalar.Scattering.Delay.DelayPairPosition

set_option autoImplicit false

/-- The unlocalized energy pair gives the physical center intensity with
one inverse Fourier factor on each of its two legs. -/
theorem newton_unlocalized_pair (c : Constants) {θ : Space3 → ℝ} (hθ : Continuous θ)
    {f : Amp} (hf : ∀ d, Continuous (fun k => f k d))
    (hfs : ∀ d, HasCompactSupport (fun k => f k d)) (b : Space3) :
    (trialFourierScale^2 : ℂ) * (∑ d : Component, ∑ e : Component, ∫ z : Space3 × Space3,
      cis ⟪b,z.2-z.1⟫_ℝ * unlocalizedPair c θ d e (fun k => f k d) (fun k => f k e) z) =
      ((∑ d : Component, ‖(trialFourierScale : ℂ) * ∫ k, cis ⟪b,k⟫_ℝ *
        ((θ k : ℂ) * toEnergy c f k d)‖ ^ 2 : ℝ) : ℂ) := by
  let F (d : Component) (k : Space3) := cis ⟪b,k⟫_ℝ * trialTaperedAmplitude c θ (fun p => f p d) k
  have hFc (d : Component) : Continuous (F d) := by
    unfold F cis trialTaperedAmplitude
    fun_prop
  have hFi (d : Component) : Integrable (F d) := by
    have hs : HasCompactSupport (trialTaperedAmplitude c θ (fun k => f k d)) := (hfs d).mul_left
    exact (hFc d).integrable_of_hasCompactSupport hs.mul_left
  rw [Finset.mul_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro d _
  have hConj : Integrable (fun k => conj (F d k)) :=
    (hFi d).mono (Complex.continuous_conj.comp (hFc d)).aestronglyMeasurable
      (Eventually.of_forall fun k => by rw [Complex.norm_conj])
  have hPair (e : Component) :
      (∫ z : Space3 × Space3,
        cis ⟪b,z.2-z.1⟫_ℝ * unlocalizedPair c θ d e (fun k => f k d) (fun k => f k e) z) =
        if d = e then conj (∫ k, F d k) * (∫ k, F d k) else 0 := by
    by_cases hde : d = e
    · subst e
      rw [ite_eq_left rfl, ← integral_conj]
      calc
        _ = ∫ z : Space3 × Space3, conj (F d z.1) * F d z.2
            ∂(volume : Measure Space3).prod volume := by
          apply integral_congr_ae
          exact Eventually.of_forall fun z => by
            dsimp only
            rw [inner_sub_right, sub_eq_add_neg, cis_add_delay]
            simp only [unlocalizedPair, ite_true, Complex.ofReal_mul, F,
              trialTaperedAmplitude, map_mul, trial_conj_cis, Complex.conj_ofReal]
            ring
        _ = _ := by
          rw [integral_prod _ (hConj.mul_prod (hFi d))]
          simp_rw [integral_const_mul, integral_mul_const]
    · simp [unlocalizedPair, hde]
  simp only [hPair, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hWave (k : Space3) : F d k = cis ⟪b,k⟫_ℝ * ((θ k : ℂ) * toEnergy c f k d) := by
    simp only [F, trialTaperedAmplitude, toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul,
      mul_assoc]
  simp only [← hWave, Complex.ofReal_pow, ← Complex.conj_mul', map_mul, Complex.conj_ofReal]
  ring

end QG.Scalar.Fields
