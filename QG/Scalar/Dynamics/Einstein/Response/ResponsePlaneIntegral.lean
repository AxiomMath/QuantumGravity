import QG.Scalar.Dynamics.Einstein.Response.ResponsePlanePolar

/-! The estimate is uniform over all finite shell masks. Only the
two incident labels are weighted. The third amplitude is an L² test. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein.ResponsePlane

open ScalarModel Boson Radiation

set_option autoImplicit false

private theorem mixed_integral :
    ∃ B ≥ (0:ℝ), ∀ {f g h : Amp},
      Amplitude (weightAmp (labelWeight 4) f) → Amplitude (weightAmp (labelWeight 4) g) →
      Amplitude h → Integrable (mixed f g h) ∧
      (∫ p, mixed f g h p) ≤ B * normAmp (weightAmp (labelWeight 4) f) *
        normAmp (weightAmp (labelWeight 4) g) * normAmp h := by
  obtain ⟨K,hK,h⟩ := product_bound
  refine ⟨3*K,by positivity,?_⟩
  intro f g a hf hg ha
  have hi := h hf hg ha
  refine ⟨integrable_finsetSum _ (fun i _ => (hi i).1),?_⟩
  unfold mixed
  rw [integral_finsetSum _ (fun i _ => (hi i).1)]
  refine (Finset.sum_le_sum (fun i _ => (hi i).2)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

theorem integral_difference (c : Constants) {D : Amp → Space3 × Space3 → ℂ}
    (hD : PulsePlaneExpansion D) :
    ∃ K ≥ (0:ℝ), ∀ (χ : Space3 × Space3 → ℝ), (∀ p, ‖χ p‖ ≤ 1) →
    ∀ {f g h : Amp}, Amplitude (weightAmp (labelWeight 4) f) →
      Amplitude (weightAmp (labelWeight 4) g) → Amplitude h →
    let N := fun u => normAmp (weightAmp (labelWeight 4) u)
    ‖∫ p, (χ p : ℂ) * (pulsePlanePolar D f (toEnergy c h) p -
      pulsePlanePolar D g (toEnergy c h) p)‖ ≤ K * (N f + N g) * N (f-g) * normAmp h := by
  obtain ⟨C,hC,hPoint⟩ := polar_difference c hD
  obtain ⟨B,hB,hIntegral⟩ := mixed_integral
  refine ⟨C*B,by positivity,?_⟩
  intro χ hχ f g h hf hg hh N
  have hfg : Amplitude (weightAmp (labelWeight 4) (f-g)) := by
    rw [weightAmp_sub]
    exact amplitude_sub hf hg
  obtain ⟨hI,h₁⟩ := hIntegral hfg hf hh
  obtain ⟨hJ,h₂⟩ := hIntegral hg hfg hh
  refine (norm_integral_le_of_norm_le ((hI.add hJ).const_mul C) ?_).trans ?_
  · filter_upwards [hPoint] with p hp
    rw [norm_mul,Complex.norm_real]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ p)).trans (hp f g h)
  · simp only [integral_const_mul, Pi.add_apply, integral_add hI hJ]
    refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC).trans_eq ?_
    unfold N
    ring

end QG.Scalar.Dynamics.Einstein.ResponsePlane
