import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialMeanCompatibility
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenMixedOrdinaryJets

/-! A uniform coefficient-gradient supplier in terms of the physical
phase mean. The oscillatory part uses the differentiated longitudinal
compatibility identity. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cutDensity_measurable from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource

set_option maxRecDepth 3500
set_option maxHeartbeats 1400000

theorem exists_reached_spatialConfigurationGradient_le_of_frozen_split :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
    ∀ (s n : ℕ), 2 ≤ s → ∀ (Q : ℝ), 0 < Q →
    ∀ (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
      (g₀ : Axis → ReducedComponent → CylinderL2) (x : Space3) (θ : ℝ) (i : Axis)
      {H E μ L R₀ R₁ : ℝ}, 0 ≤ H → 0 ≤ E → 0 ≤ μ → 0 ≤ R₀ → 0 ≤ R₁ →
    K * (ε ^ (10 : ℕ))⁻¹ * max H E ≤ L →
    (∀ b j, u (.inr (b.succ,j)) = cylinderCut n (g₀ b j) + cylinderCutDerivative Q n b (u (.inl j))) →
    let Z j := sourceDensity s (configurationSources s n a u j)
    let z p j := realEnvelopeMode (Z j) p
    let V (j : ReducedComponent) l ξ := cylinderCut n (u (.inr (((2 : Axis).succ),j))) (l,ξ)
    let R b j (p : Space3 × ℝ) :=
      realEnvelopeMode (phaseModeDerivative Q b (sourceDensity s (a j))) p -
        (cylinderCutReadout n 0 p.2 p.1 (g₀ b j)).re
    (∀ j, modeSourceNorm 2 1 (sourceDensity s (a j)) ≤ ENNReal.ofReal (H*μ^2)) →
    (∀ j, eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => cylinderCut n (u (.inl j)) (l,ξ)))
      2 phaseFrequencyMeasure ≤ ENNReal.ofReal (H*μ^2)) →
    (∀ j, eLpNorm (cylinderRescaledMode ε 5 (V j)) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal (E * μ)) →
    (∀ φ j, |R i j (x,φ)| ≤ R₀) →
    (∀ φ j, DifferentiableAt ℝ (R 2 j) (x,φ) ∧ |envelopeLineD (R 2 j) (x,φ) i| ≤ R₁) →
    ‖envelopeLineD z (x,θ) i‖ ≤
      carrierReachedMeanRate n u + R₀ + ((L * μ + L * μ ^ 2 + R₁) / Q) * (2 * Real.pi) := by
  obtain ⟨Kv,hKv,hJet⟩ := exists_realEnvelopeMode_ordinary_jets_le_of_orderTen
  obtain ⟨Kz,hKz,hZjet⟩ := exists_configuration_ordinary_second_jet_le_of_frozen_split
  let K := Kv+Kz+‖(auxFourierNormalization : ℂ)‖
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hKvK : Kv ≤ K := (le_add_of_nonneg_right hKz).trans (le_add_of_nonneg_right (norm_nonneg _))
  refine ⟨K,hK,?_⟩
  intro ε hε hε₁ s n hs Q hQ a u g₀ x θ i H E μ L R₀ R₁ hH hE hμ hR₀ hR₁ hPrice hFlow
    Z z V R hA hZcap hVcap hR hRd
  have hL : 0 ≤ L := (show 0 ≤ K * (ε ^ (10 : ℕ))⁻¹ * max H E by positivity).trans hPrice
  have hHL := (mul_le_mul_of_nonneg_left (le_max_left H E) (by positivity : 0 ≤ K * (ε ^ (10 : ℕ))⁻¹)).trans hPrice
  have hEL := (mul_le_mul_of_nonneg_left (le_max_right H E) (by positivity : 0 ≤ K * (ε ^ (10 : ℕ))⁻¹)).trans hPrice
  have hZm j := sourceDensity_measurable s (configurationSources s n a u j)
  have hVm (j : ReducedComponent) : ∀ l, Measurable (V j l) :=
    cutDensity_measurable n (u (.inr (((2 : Axis).succ),j)))
  have hZ₁ j : modeSourceNorm 1 1 (Z j) < (∞ : ℝ≥0∞) :=
    ((modeSourceNorm_order_mono (show 1 ≤ s by omega) 1 (Z j)).trans_eq
      (modeSourceNorm_sourceDensity s (configurationSources s n a u j))).trans_lt enorm_lt_top
  have hM : 0 ≤ L * μ + L * μ ^ 2 + R₁ := by positivity
  have hAngle (φ : ℝ) (j : ReducedComponent) :
      |Q * realEnvelopeMode (angularModeDerivative (phaseModeDerivative 0 i (Z j))) (x,φ)| ≤
        L * μ + L * μ ^ 2 + R₁ := by
    have he := carrierReachedMean_spatialAngular_compatibility s n hs Q (x,φ) i a u j (g₀ 2 j)
      (hFlow 2 j) (hRd φ j).1
    change Q * realEnvelopeMode (angularModeDerivative (phaseModeDerivative 0 i (Z j))) (x,φ) =
      realEnvelopeMode (phaseModeDerivative 0 i (V j)) (x,φ) -
      realEnvelopeMode (phaseModeDerivative 0 i (phaseModeDerivative 0 2 (Z j))) (x,φ) +
      envelopeLineD (R 2 j) (x,φ) i at he
    rw [he]
    have hVj : |realEnvelopeMode (phaseModeDerivative 0 i (V j)) (x,φ)| ≤ L * μ := by
      refine ((hJet hε hε₁ (hVm j) (mul_nonneg hE hμ) (hVcap j) (x,φ)).2.1 i).trans ?_
      calc
        _ = (Kv*(ε^10)⁻¹*E)*μ := by ring
        _ ≤ (K*(ε^10)⁻¹*E)*μ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKvK (by positivity)) hE) hμ
        _ ≤ L*μ := mul_le_mul_of_nonneg_right hEL hμ
    have hInv : 1 ≤ (ε^10)⁻¹ := one_le_inv₀ (by positivity) |>.mpr (pow_le_one₀ hε.le hε₁)
    have hZj : |realEnvelopeMode (phaseModeDerivative 0 i (phaseModeDerivative 0 2 (Z j))) (x,φ)| ≤ L*μ^2 := by
      refine (hZjet hε hε₁ s n a u j (mul_nonneg hH (sq_nonneg μ)) (mul_nonneg hH (sq_nonneg μ))
        (hA j) (hZcap j) (x,φ) i 2).trans ?_
      have hN : ‖(auxFourierNormalization : ℂ)‖*(H*μ^2) ≤
          ‖(auxFourierNormalization : ℂ)‖*((ε^10)⁻¹*(H*μ^2)) :=
        mul_le_mul_of_nonneg_left
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hInv (mul_nonneg hH (sq_nonneg μ)))
          (norm_nonneg _)
      refine (add_le_add hN le_rfl).trans ?_
      calc
        _ ≤ (K*(ε^10)⁻¹*H)*μ^2 := by
          dsimp only [K]
          nlinarith only [mul_nonneg hKv (mul_nonneg (show 0 ≤ (ε^10)⁻¹ by positivity)
            (mul_nonneg hH (sq_nonneg μ)))]
        _ ≤ L*μ^2 := mul_le_mul_of_nonneg_right hHL (sq_nonneg μ)
    exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hVj hZj)) (hRd φ j).2)
  have hNonneg : 0 ≤ carrierReachedMeanRate n u + R₀ +
      ((L * μ + L * μ ^ 2 + R₁) / Q) * (2 * Real.pi) := by
    have := carrierReachedMeanRate_nonneg n u
    positivity
  refine (pi_norm_le_iff_of_nonneg hNonneg).mpr fun j => ?_
  rw [envelopeLineD_realEnvelopeMode_pi Z hZm hZ₁ (x,θ) i j, Real.norm_eq_abs]
  exact abs_reachedConfigSpatial_le_mean_and_angular s n hs Q hQ x θ i a u j (g₀ i j)
    (hFlow i j) hR₀ hM (fun φ => hR φ j) (fun φ => hAngle φ j)

end QG.Scalar.Geometry.AuxiliaryPrice
