import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierNormalizedLiftedReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialMeanCompatibility
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierLongitudinalCoefficientPrices

/-! Exact normalized configuration gradient and the prices for the
commuted principal coefficients on the reached state. -/

noncomputable section
open ContinuousLinearMap MeasureTheory QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 3500
set_option maxHeartbeats 2600000

theorem reachedConfiguration_envelopeLiftedD_eq (s n : ℕ) (hs : 1 ≤ s) (Q : ℝ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
    (j : ReducedComponent) (g₀ : CylinderL2) (p : Space3 × ℝ)
    (hFlow : u (.inr (((2 : Axis).succ),j)) =
      cylinderCut n g₀ + cylinderCutDerivative Q n 2 (u (.inl j))) :
    let F := sourceDensity s (configurationSources s n a u j)
    let W := (cylinderCutReadout n 0 p.2 p.1 (u (.inr (((2 : Axis).succ),j)))).re
    let Tail := realEnvelopeMode (phaseModeDerivative Q 2 (sourceDensity s (a j))) p -
      (cylinderCutReadout n 0 p.2 p.1 g₀).re
    envelopeLiftedD Q (realEnvelopeMode F) p = W + Tail := by
  intro F W Tail
  have hf := sourceDensity_measurable s (configurationSources s n a u j)
  have hF₁ : modeSourceNorm 1 1 F < (⊤ : ℝ≥0∞) :=
    ((modeSourceNorm_order_mono hs 1 F).trans_eq
      (modeSourceNorm_sourceDensity s (configurationSources s n a u j))).trans_lt enorm_lt_top
  have h := carrierReachedMean_angular_compatibility s n hs Q p.2 p.1 a u j g₀ hFlow
  change Q * realEnvelopeMode (angularModeDerivative F) p =
    W - (realEnvelopeMode (phaseModeDerivative 0 2 F) p - Tail) at h
  rw [envelopeLiftedD_realEnvelopeMode Q F hf hF₁]
  unfold realEnvelopeMode
  rw [evalMode_liftedDerivative_unshifted_eq (f := F) hf hF₁ Q p.2 p.1 2]
  simp only [ite_true, Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change realEnvelopeMode (phaseModeDerivative 0 2 F) p +
    Q * realEnvelopeMode (angularModeDerivative F) p = W + Tail
  linarith

theorem exists_reached_normalizedLongitudinal_principal_prices :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
    ∀ (s n : ℕ), 1 ≤ s → ∀ (Q : ℝ), 0 < Q →
    ∀ (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
      (g₀ : ReducedComponent → CylinderL2) (p : Space3 × ℝ) {μ L : ℝ},
    0 ≤ μ → 0 ≤ L →
    (∀ j, u (.inr (((2 : Axis).succ),j)) =
      cylinderCut n (g₀ j) + cylinderCutDerivative Q n 2 (u (.inl j))) →
    let z (q : Space3 × ℝ) j := realEnvelopeMode (sourceDensity s (configurationSources s n a u j)) q
    ‖z p‖ < δ →
    (∀ j, |(cylinderCutReadout n 0 p.2 p.1 (u (.inr (((2 : Axis).succ),j)))).re| ≤ L * μ) →
    (∀ j, |realEnvelopeMode (phaseModeDerivative Q 2 (sourceDensity s (a j))) p -
      (cylinderCutReadout n 0 p.2 p.1 (g₀ j)).re| ≤ L * μ) →
    (DifferentiableAt ℝ (reducedLongitudinalVelocityCoeff ∘ z) p ∧
      |Q⁻¹ * envelopeLiftedD Q (reducedLongitudinalVelocityCoeff ∘ z) p| ≤ K * (L * μ / Q)) ∧
    (DifferentiableAt ℝ (reducedLongitudinalGradientCoeff ∘ z) p ∧
      |Q⁻¹ * envelopeLiftedD Q (reducedLongitudinalGradientCoeff ∘ z) p| ≤ K * (L * μ / Q)) := by
  obtain ⟨δ,K,hδ,hK,hCoeff⟩ := exists_reducedLongitudinalCoefficient_prices
  refine ⟨δ,2*K,hδ,by positivity,?_⟩
  intro s n hs Q hQ a u g₀ p μ L hμ hL hComp z hSmall hW hTail
  let F j := sourceDensity s (configurationSources s n a u j)
  have hZ₁ (j : ReducedComponent) : modeSourceNorm 1 1 (F j) < (⊤ : ℝ≥0∞) :=
    ((modeSourceNorm_order_mono hs 1 (F j)).trans_eq
      (modeSourceNorm_sourceDensity s (configurationSources s n a u j))).trans_lt enorm_lt_top
  have hdZ := (contDiff_pi.mpr (fun j : ReducedComponent => contDiff_realEnvelopeMode 1
    (sourceDensity_measurable s (configurationSources s n a u j)) (hZ₁ j)) :
      ContDiff ℝ 1 z).differentiable one_ne_zero p
  have hZ : ‖fderiv ℝ z p (axis 2,Q)‖ ≤ 2 * (L * μ) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    rw [Real.norm_eq_abs]
    have hEval (j : ReducedComponent) :
        fderiv ℝ z p (axis 2,Q) j = envelopeLiftedD Q (fun q => z q j) p := by
      have h := ((ContinuousLinearMap.proj j).hasFDerivAt.comp p hdZ.hasFDerivAt).fderiv
      exact (congrArg (fun M : Space3 × ℝ →L[ℝ] ℝ => M (axis 2,Q)) h).symm
    rw [hEval, reachedConfiguration_envelopeLiftedD_eq s n hs Q a u j (g₀ j) p (hComp j)]
    exact ((abs_add_le _ _).trans (add_le_add (hW j) (hTail j))).trans_eq (by ring)
  obtain ⟨_,_,_,hA,hB,hAd,hBd⟩ := hCoeff (z p) hSmall
  have hApply (G : (ReducedComponent → ℝ) → ℝ) (hG : DifferentiableAt ℝ G (z p))
      (hG' : ‖fderiv ℝ G (z p)‖ ≤ K) :
      DifferentiableAt ℝ (G ∘ z) p ∧
        |Q⁻¹ * envelopeLiftedD Q (G ∘ z) p| ≤ 2 * K * (L * μ / Q) := by
    refine ⟨hG.comp p hdZ,?_⟩
    have hD := (hG.hasFDerivAt.comp p hdZ.hasFDerivAt).fderiv
    rw [envelopeLiftedD,hD,ContinuousLinearMap.comp_apply,abs_mul,abs_of_nonneg (inv_nonneg.mpr hQ.le),
      ← Real.norm_eq_abs]
    calc
      _ ≤ Q⁻¹ * (K * (2 * (L * μ))) := mul_le_mul_of_nonneg_left
        (((fderiv ℝ G (z p)).le_opNorm _).trans (mul_le_mul hG' hZ (norm_nonneg _) hK))
        (inv_nonneg.mpr hQ.le)
      _ = _ := by rw [div_eq_mul_inv]; ring
  exact ⟨hApply _ (hAd.differentiableAt (by decide)) hA,hApply _ (hBd.differentiableAt (by decide)) hB⟩

end QG.Scalar.Geometry.AuxiliaryPrice
