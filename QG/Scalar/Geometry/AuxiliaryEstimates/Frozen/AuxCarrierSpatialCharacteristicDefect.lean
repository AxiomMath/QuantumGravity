import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanJetPrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierOrderTenCharacteristicDefect

/-! Ordinary differentiation of the original compressed-velocity defect. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 3500
set_option maxHeartbeats 1600000

open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private measurable_cylinderL2Density from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierConfigurationPrices
open private weightedCut_memLp from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource
open private fderiv_realEnvelopeMode_apply_space from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOrdinaryMeanJets
open private abs_realEnvelopeMode_le from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanJetPrices

private theorem velocityDefect_weightedFour_lt_top
    (n : ℕ) (v f : CylinderL2) (hv : cylinderCut n v = v)
    (hf : eLpNorm (cylinderWeightedMode 4 (fun l k => f (l,k))) 2 phaseFrequencyMeasure < ⊤) :
    eLpNorm (cylinderWeightedMode 4 (fun l k => (v - f : CylinderL2) (l,k)))
      2 phaseFrequencyMeasure < ⊤ := by
  have hV : eLpNorm (cylinderWeightedMode 4 (fun l k => v (l,k))) 2 phaseFrequencyMeasure < ⊤ := by
    rw [← hv]
    exact (weightedCut_memLp 4 n v).eLpNorm_lt_top
  have he : cylinderWeightedMode 4 (fun l k => (v - f : CylinderL2) (l,k))
      =ᵐ[phaseFrequencyMeasure] cylinderWeightedMode 4 (fun l k => v (l,k)) -
        cylinderWeightedMode 4 (fun l k => f (l,k)) := by
    filter_upwards [Lp.coeFn_sub v f] with p hp
    simp only [cylinderWeightedMode, hp, Pi.sub_apply, mul_sub]
  rw [eLpNorm_congr_ae he]
  exact (eLpNorm_sub_le (by norm_num)).trans_lt (ENNReal.add_lt_top.mpr ⟨hV, hf⟩)

/-- The original compressed-velocity defect is differentiable and its
ordinary spatial derivatives tend uniformly to zero on the order-ten
caps. The Fourier measure is the product of phase counting measure and
spatial Lebesgue measure. The cutoff threshold is at fixed ε and Q. -/
theorem eventually_cylinderCompressedField_spatialDefect_of_orderTen {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (Q : ℝ)
    {H E : ℝ≥0∞} (hH : H < ⊤) (hE : E < ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ᶠ n : ℕ in atTop, ∀ (a : ReducedComponent → HarmonicLp 1)
        (u : CylinderReducedState) (j : ReducedComponent),
      let Z := configurationSources s n a u
      ‖Z‖ₑ < δ → ‖cylinderMassSource M s Z‖ ≤ 1/2 →
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (Z j)) ≤ H) →
      (∀ k, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) ≤ E) →
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      let e := cylinderCompressedField P M s n Q a u (.inr (0,j)) - f
      let R := realEnvelopeMode (fun l k => e (l,k))
      ContDiff ℝ 2 R ∧ ∀ p : Space3 × ℝ, ∀ i, |envelopeLineD R p i| ≤ η := by
  obtain ⟨δ,G,hδ,hG,hAcc⟩ :=
    exists_cylinderReducedAcceleration_ordinaryEight_of_orderTen_le P s hε hε₁ Q hH hE
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_evalMode_compressedVelocity_error_lowJets_le hη hG] with n hn
  intro a u j Z hZ hMass hConf hRate f e R
  let v := cylinderCompressedField P M s n Q a u (.inr (0,j))
  have hf := hAcc n a u j hZ hConf hRate
  have hv : cylinderCut n v = v :=
    (cylinderTimeBlock_inverse_projected n (cylinderMassSource M s Z)
      (hMass.trans_lt (by norm_num)) (cylinderBeforeDivision P M s n Q a u j)).1
  let F : ModeDensity := fun l k => e (l,k)
  have hm := measurable_cylinderL2Density e
  have heLp : MemLp (cylinderWeightedMode 4 F) 2 phaseFrequencyMeasure :=
    velocityDefect_weightedFour_lt_top n v f hv (hf.trans_lt hG)
  have hF₂ := (developedSource_prices_finite_of_cylinderL2 2 hm heLp).1
  have hF₁ := (modeSourceNorm_order_mono (by decide : 1 ≤ 2) 1 F).trans_lt hF₂
  refine ⟨contDiff_realEnvelopeMode 2 hm hF₂, fun p i => ?_⟩
  change |envelopeLineD (realEnvelopeMode F) p i| ≤ η
  rw [fderiv_realEnvelopeMode_apply_space hm hF₁]
  apply abs_realEnvelopeMode_le p hη.le
  have hj := hn (cylinderMassSource M s Z) f hMass hf ![i.succ] Finset.univ
    (by decide) 0 p.2 p.1
  have he : (fun l k => cylinderEnvelopeJet ![i.succ] Finset.univ e (l,k)) =
      phaseModeDerivative 0 i F := by
    funext l k
    simp [cylinderEnvelopeJet, cylinderEnvelopeSymbol, F, phaseModeDerivative]
  change ‖evalMode 0 (fun l k => cylinderEnvelopeJet ![i.succ] Finset.univ e (l,k)) p.2 p.1‖ₑ ≤ _ at hj
  rwa [he] at hj

end QG.Scalar.Geometry.AuxiliaryPrice
