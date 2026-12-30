import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenSpatialGradient
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierSpatialEntranceTail

/-! Ordinary configuration gradients and the physical entrance tail
needed for the reached high-order energy forcing. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4500000 in
/-- On the real reached flow the ordinary gradient cost is the mean
rate plus a quadratic-size price. The latter covers the compatible
angular mode and the discarded derivative of the original entrance. -/
theorem exists_eventually_carrierReached_forcingGradient_le_frozen :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : ℕ), 2 ≤ s →
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
    ∀ (Q : ℝ), 1 ≤ Q →
    ∀ {H E μ L B₀ : ℝ}, 0 ≤ H → 0 ≤ E → 0 < μ → μ ≤ 1 → 0 ≤ B₀ →
    K*(ε^10)⁻¹*max H E ≤ L → L ≤ Q*μ →
    ∀ᶠ n : ℕ in atTop, ∀ (a : ReducedComponent → HarmonicLp 1)
      (u : CylinderReducedState) (g₀ : Axis → ReducedComponent → CylinderL2),
      (∀ b j l, (fun ξ => g₀ b j (l,ξ)) =ᵐ[volume] phaseModeDerivative Q b (sourceDensity s (a j)) l) →
      (∀ b j, eLpNorm (cylinderWeightedMode 4 (fun l ξ => g₀ b j (l,ξ))) 2 phaseFrequencyMeasure ≤
        ENNReal.ofReal B₀) →
      (∀ b j, u (.inr (b.succ,j)) = cylinderCut n (g₀ b j) + cylinderCutDerivative Q n b (u (.inl j))) →
      let Z j := sourceDensity s (configurationSources s n a u j)
      (∀ j, modeSourceNorm 2 1 (sourceDensity s (a j)) ≤ ENNReal.ofReal (H*μ^2)) →
      (∀ j, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u (.inl j)) (l,ξ)) ≤
        ENNReal.ofReal (H*μ^2)) →
      (∀ k : ReducedRate, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) ≤
        ENNReal.ofReal (E*μ)) →
      (∀ b j θ x, ‖(evalMode 0 (phaseModeDerivative Q b (sourceDensity s (a j))) θ x).re -
        (cylinderCutReadout n 0 θ x (g₀ b j)).re‖ ≤ μ^2) ∧
      ∀ j (i : Axis) θ x, ‖(evalMode 0 (phaseModeDerivative 0 i (Z j)) θ x).re‖ ≤
        carrierReachedMeanRate n u + (1+6*Real.pi)*μ^2 := by
  obtain ⟨K,hK,hGrad⟩ := exists_reached_spatialConfigurationGradient_le_of_frozen_split
  obtain ⟨J,hJ,hEntrance⟩ := exists_spatialEntranceTail_value_and_derivative_le
  refine ⟨K,hK,?_⟩
  intro s hs ε hε hε₁ Q hQ H E μ L B₀ hH hE hμ hμ₁ hB₀ hPrice hLQ
  have hbase : Tendsto (fun n : ℕ => 1 + (n : ℝ)^2) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have hTailLim : Tendsto (fun n : ℕ => J * (1 + (n : ℝ)^2)⁻¹ * B₀) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,zero_mul] using
      ((tendsto_inv_atTop_zero.comp hbase).const_mul J).mul_const B₀
  filter_upwards [hTailLim.eventually_lt_const (sq_pos_of_pos hμ)] with n hn
  intro a u g₀ hMatch hEntranceNorm hComp Z hFixed hHigh hRate
  let R b j (p : Space3 × ℝ) :=
    realEnvelopeMode (phaseModeDerivative Q b (sourceDensity s (a j))) p -
      (cylinderCutReadout n 0 p.2 p.1 (g₀ b j)).re
  have hTail b j := hEntrance s n hs Q b (a j) (g₀ b j) (hMatch b j) hB₀ (hEntranceNorm b j)
  have hTailLe (b : Axis) (j : ReducedComponent) (p : Space3 × ℝ) : |R b j p| ≤ μ^2 :=
    (((hTail b j).2 p).1).trans hn.le
  refine ⟨fun b j θ x => hTailLe b j (x,θ),?_⟩
  intro j i θ x
  have hQpos := zero_lt_one.trans_le hQ
  let z (p : Space3 × ℝ) j := realEnvelopeMode (Z j) p
  have hGl := hGrad hε hε₁ s n hs Q hQpos a u g₀ x θ i hH hE hμ.le (sq_nonneg μ) (sq_nonneg μ)
    hPrice hComp hFixed hHigh (fun j => hRate _) (fun φ j => hTailLe i j (x,φ))
    (fun φ j => ⟨(hTail 2 j).1.differentiable (by decide) (x,φ),(((hTail 2 j).2 (x,φ)).2 i).trans hn.le⟩)
  have hZ₁ (j : ReducedComponent) : modeSourceNorm 1 1 (Z j) < ∞ :=
    ((modeSourceNorm_order_mono (show 1 ≤ s by omega) 1 _).trans_eq
      (modeSourceNorm_sourceDensity s (configurationSources s n a u j))).trans_lt enorm_lt_top
  change ‖realEnvelopeMode (phaseModeDerivative 0 i (Z j)) (x,θ)‖ ≤ _
  rw [← envelopeLineD_realEnvelopeMode_pi Z (fun j => sourceDensity_measurable s (configurationSources s n a u j))
    hZ₁ (x,θ) i j]
  refine ((norm_le_pi_norm (envelopeLineD z (x,θ) i) j).trans hGl).trans ?_
  have hL : 0 ≤ L := (show 0 ≤ K*(ε^10)⁻¹*max H E by positivity).trans hPrice
  have hLμ : L*μ ≤ Q*μ^2 := by nlinarith only [mul_le_mul_of_nonneg_right hLQ hμ.le]
  have hLμ₂ : L*μ^2 ≤ L*μ := by
    exact mul_le_mul_of_nonneg_left (by simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hμ₁ hμ.le) hL
  have hμQ : μ^2 ≤ Q*μ^2 := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ (sq_nonneg μ)
  have hSum : (L*μ+L*μ^2+μ^2)/Q ≤ 3*μ^2 := (div_le_iff₀ hQpos).mpr
    (by nlinarith only [hLμ,hLμ₂,hμQ])
  have hSum' := mul_le_mul_of_nonneg_right hSum (by positivity : 0 ≤ 2*Real.pi)
  linarith only [hSum']

end QG.Scalar.Geometry.AuxiliaryPrice
