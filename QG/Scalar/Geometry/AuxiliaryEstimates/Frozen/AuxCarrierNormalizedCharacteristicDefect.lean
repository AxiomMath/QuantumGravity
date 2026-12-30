import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialCharacteristicDefect

/-! The same full compression error pays the uncommuted and normalized
lifted longitudinal equations. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private measurable_cylinderL2Density from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierConfigurationPrices
open private abs_realEnvelopeMode_le from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanJetPrices
open private velocityDefect_weightedFour_lt_top from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialCharacteristicDefect

set_option maxRecDepth 3500
set_option maxHeartbeats 2200000

theorem eventually_cylinderCompressedField_normalizedCharacteristicDefect_of_orderTen
    {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (Q : ℝ) (hQ : 1 ≤ Q)
    {H E : ℝ≥0∞} (hH : H < ⊤) (hE : E < ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧
    ∀ᶠ n : ℕ in atTop, ∀ (a : ReducedComponent → HarmonicLp 1)
        (u : CylinderReducedState) (j : ReducedComponent),
      let Z := configurationSources s n a u
      ‖Z‖ₑ < δ → ‖cylinderMassSource M s Z‖ ≤ 1/2 →
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (Z j)) ≤ H) →
      (∀ k, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) ≤ E) →
      let e := cylinderCompressedField P M s n Q a u (.inr (0,j)) -
        accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      let F : ModeDensity := fun l k => e (l,k)
      modeSourceNorm 1 1 F < ⊤ ∧ ∀ p : Space3 × ℝ, |realEnvelopeMode F p| ≤ η ∧
        |realEnvelopeMode (phaseModeDerivative Q 2 F) p| ≤ Q * η := by
  obtain ⟨δ,G,hδ,hG,hAcc⟩ :=
    exists_cylinderReducedAcceleration_ordinaryEight_of_orderTen_le P s hε hε₁ Q hH hE
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_evalMode_compressedVelocity_error_lowJets_le (half_pos hη) hG] with n hn
  intro a u j Z hZ hMass hConf hRate e F
  let v := cylinderCompressedField P M s n Q a u (.inr (0,j))
  let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
  have hf := hAcc n a u j hZ hConf hRate
  have hv : cylinderCut n v = v :=
    (cylinderTimeBlock_inverse_projected n (cylinderMassSource M s Z)
      (hMass.trans_lt (by norm_num)) (cylinderBeforeDivision P M s n Q a u j)).1
  have hm := measurable_cylinderL2Density e
  have he : MemLp (cylinderWeightedMode 4 F) 2 phaseFrequencyMeasure :=
    velocityDefect_weightedFour_lt_top n v f hv (hf.trans_lt hG)
  have hF₂ := (developedSource_prices_finite_of_cylinderL2 2 hm he).1
  have hF₁ := (modeSourceNorm_order_mono (by decide : 1 ≤ 2) 1 F).trans_lt hF₂
  refine ⟨hF₁,?_⟩
  intro p
  have hjet (d : ℕ) (I : Fin d → Index) (S : Finset (Fin d)) (hS : S.card ≤ 2) :
      |realEnvelopeMode (fun l k => cylinderEnvelopeJet I S e (l,k)) p| ≤ η / 2 :=
    abs_realEnvelopeMode_le p (by positivity)
      (hn (cylinderMassSource M s Z) f hMass hf I S hS 0 p.2 p.1)
  have hValue := hjet 0 ![] ∅ (by decide)
  have hOrd := hjet 1 ![((2 : Axis).succ)] Finset.univ (by decide)
  have hAngle := hjet 1 ![(0 : Index)] Finset.univ (by decide)
  have hValue' : (fun l k => cylinderEnvelopeJet (![] : Fin 0 → Index) ∅ e (l,k)) = F := by
    funext l k
    simp [cylinderEnvelopeJet,F]
  have hOrd' (i : Axis) : (fun l k => cylinderEnvelopeJet ![i.succ] Finset.univ e (l,k)) =
      phaseModeDerivative 0 i F := by
    funext l k
    simp [cylinderEnvelopeJet,cylinderEnvelopeSymbol,F,phaseModeDerivative]
  have hAngle' : (fun l k => cylinderEnvelopeJet ![(0 : Index)] Finset.univ e (l,k)) =
      angularModeDerivative F := by
    funext l k
    simp [cylinderEnvelopeJet,cylinderEnvelopeSymbol,F,angularModeDerivative]
  rw [hValue'] at hValue
  rw [hOrd' 2] at hOrd
  rw [hAngle'] at hAngle
  refine ⟨hValue.trans (by linarith),?_⟩
  unfold realEnvelopeMode
  rw [evalMode_liftedDerivative_unshifted_eq (f := F) hm hF₁ Q p.2 p.1 2]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change |realEnvelopeMode (phaseModeDerivative 0 2 F) p +
    Q * realEnvelopeMode (angularModeDerivative F) p| ≤ Q * η
  calc
    _ ≤ |realEnvelopeMode (phaseModeDerivative 0 2 F) p| +
        Q * |realEnvelopeMode (angularModeDerivative F) p| := by
      simpa only [abs_mul,abs_of_nonneg (zero_le_one.trans hQ)] using
        abs_add_le (realEnvelopeMode (phaseModeDerivative 0 2 F) p)
          (Q * realEnvelopeMode (angularModeDerivative F) p)
    _ ≤ η / 2 + Q * (η / 2) := add_le_add hOrd (mul_le_mul_of_nonneg_left hAngle (zero_le_one.trans hQ))
    _ ≤ Q * (η / 2) + Q * (η / 2) :=
      add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ (by positivity : 0 ≤ η / 2)) le_rfl
    _ = _ := by ring

end QG.Scalar.Geometry.AuxiliaryPrice
