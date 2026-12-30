import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowJets
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialMeanCompatibility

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

theorem exists_reached_spatialConfigurationGradient_le_of_separate_entrance_price :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
    ∀ (s n : ℕ), 2 ≤ s → ∀ (Q : ℝ), 1 ≤ Q →
    ∀ (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
      (g₀ : Axis → ReducedComponent → CylinderL2) (x : Space3) (θ : ℝ) (i : Axis)
      {B H E μ L R₀ R₁ : ℝ}, 0 ≤ B → 0 ≤ H → 0 ≤ E → 0 ≤ μ → 0 ≤ R₀ → 0 ≤ R₁ →
    K * (B + (ε ^ (10 : ℕ))⁻¹ * max H E) ≤ L →
    (∀ b j, u (.inr (b.succ,j)) = cylinderCut n (g₀ b j) + cylinderCutDerivative Q n b (u (.inl j))) →
    let Z j := sourceDensity s (configurationSources s n a u j)
    let z p j := realEnvelopeMode (Z j) p
    let V (j : ReducedComponent) l ξ := cylinderCut n (u (.inr (((2 : Axis).succ),j))) (l,ξ)
    let R b j (p : Space3 × ℝ) :=
      realEnvelopeMode (phaseModeDerivative Q b (sourceDensity s (a j))) p -
        (cylinderCutReadout n 0 p.2 p.1 (g₀ b j)).re
    (∀ j, modeSourceNorm 2 1 (sourceDensity s (a j)) ≤ ENNReal.ofReal (B*μ^2)) →
    (∀ j, eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => cylinderCut n (u (.inl j)) (l,ξ)))
      2 phaseFrequencyMeasure ≤ ENNReal.ofReal (H * μ ^ 2)) →
    (∀ j, eLpNorm (cylinderRescaledMode ε 5 (V j)) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal (E * μ)) →
    (∀ φ j, |R i j (x,φ)| ≤ R₀) →
    (∀ φ j, DifferentiableAt ℝ (R 2 j) (x,φ) ∧ |envelopeLineD (R 2 j) (x,φ) i| ≤ R₁) →
    ‖envelopeLineD z (x,θ) i‖ ≤
      carrierReachedMeanRate n u + R₀ + ((L * μ + L * μ ^ 2 + R₁) / Q) * (2 * Real.pi) := by
  obtain ⟨K₁,hK₁,hJet⟩ := exists_realEnvelopeMode_ordinary_jets_le_of_orderTen
  obtain ⟨K₂,hK₂,hConf⟩ := exists_configuration_frozen_low_jets_le
  let K := max K₁ K₂
  have hK : 0 ≤ K := hK₁.trans (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro ε hε hε₁ s n hs Q hQ a u g₀ x θ i B H E μ L R₀ R₁ hB hH hE hμ hR₀ hR₁ hPrice hFlow
    Z z V R hBcap hZcap hVcap hR hRd
  have hQ₀ := zero_lt_one.trans_le hQ
  have hL : 0 ≤ L :=
    (show 0 ≤ K * (B + (ε ^ (10 : ℕ))⁻¹ * max H E) by positivity).trans hPrice
  have hHL : K₂ * (B + (ε^10)⁻¹ * H) ≤ L :=
    (mul_le_mul (le_max_right _ _) (add_le_add_right
      (mul_le_mul_of_nonneg_left (le_max_left H E) (show 0 ≤ (ε^10)⁻¹ by positivity)) B)
      (by positivity) hK).trans hPrice
  have hEL : K₁ * (ε^10)⁻¹ * E ≤ L := by
    rw [mul_assoc]
    exact (mul_le_mul (le_max_left _ _) ((mul_le_mul_of_nonneg_left (le_max_right H E)
      (show 0 ≤ (ε^10)⁻¹ by positivity)).trans (le_add_of_nonneg_left hB)) (by positivity) hK).trans hPrice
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
    have hVj : |realEnvelopeMode (phaseModeDerivative 0 i (V j)) (x,φ)| ≤ L * μ := ((hJet hε hε₁ (hVm j) (mul_nonneg hE hμ) (hVcap j) (x,φ)).2.1 i).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hEL hμ)
    have hZj : |realEnvelopeMode (phaseModeDerivative 0 i (phaseModeDerivative 0 2 (Z j))) (x,φ)| ≤ L*μ^2 := by
      refine ((hConf hε hε₁ Q hQ s n a u j (mul_nonneg hB (sq_nonneg μ))
        (mul_nonneg hH (sq_nonneg μ)) (hBcap j) (hZcap j) (x,φ)).2.2.2 i 2).trans ?_
      rw [← mul_assoc _ H,← add_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hHL (sq_nonneg μ)
    exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hVj hZj)) (hRd φ j).2)
  have hNonneg : 0 ≤ carrierReachedMeanRate n u + R₀ +
      ((L * μ + L * μ ^ 2 + R₁) / Q) * (2 * Real.pi) := by
    have := carrierReachedMeanRate_nonneg n u
    positivity
  refine (pi_norm_le_iff_of_nonneg hNonneg).mpr fun j => ?_
  rw [envelopeLineD_realEnvelopeMode_pi Z hZm hZ₁ (x,θ) i j, Real.norm_eq_abs]
  exact abs_reachedConfigSpatial_le_mean_and_angular s n hs Q hQ₀ x θ i a u j (g₀ i j)
    (hFlow i j) hR₀ hM (fun φ => hR φ j) (fun φ => hAngle φ j)

end QG.Scalar.Geometry.AuxiliaryPrice
