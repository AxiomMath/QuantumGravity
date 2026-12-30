import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialCharacteristicDefect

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

open private velocityDefect_weightedFour_lt_top from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialCharacteristicDefect

/-- The original compressed-velocity defect is differentiable and its
ordinary spatial derivatives tend uniformly to zero on the order-ten
caps. The Fourier measure is the product of phase counting measure and
spatial Lebesgue measure. The cutoff threshold is at fixed ε and Q. -/
theorem eventually_cylinderCompressedField_spatialDefect_of_acceleration
    {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) (Q : ℝ)
    {G : ℝ≥0∞} (hG : G < ⊤) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (a : ReducedComponent → HarmonicLp 1)
        (u : CylinderReducedState) (j : ReducedComponent),
      let Z := configurationSources s n a u
      ‖cylinderMassSource M s Z‖ ≤ 1/2 →
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      eLpNorm (cylinderWeightedMode 4 (fun l k => f (l,k))) 2 phaseFrequencyMeasure ≤ G →
      let e := cylinderCompressedField P M s n Q a u (.inr (0,j)) - f
      let R := realEnvelopeMode (fun l k => e (l,k))
      ContDiff ℝ 2 R ∧ ∀ p : Space3 × ℝ, ∀ i, |envelopeLineD R p i| ≤ η := by
  filter_upwards [eventually_evalMode_compressedVelocity_error_lowJets_le hη hG] with n hn
  intro a u j Z hMass f hf e R
  let v := cylinderCompressedField P M s n Q a u (.inr (0,j))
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
