import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierNormalizedLiftedReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanJetPrices

/-! Mixed ordinary and normalized lifted jets from the original
tenth-order envelope cap. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private abs_realEnvelopeMode_le from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanJetPrices

set_option maxRecDepth 3500
set_option maxHeartbeats 4500000

private theorem cylinderEnvelopeDifferentiated_cons_space {d : ℕ} (I : Fin d → Option Index)
    (a : Axis) (f : ModeDensity) :
    cylinderEnvelopeDifferentiated 1 (Fin.cons (some a.succ) I) f =
      phaseModeDerivative 0 a (cylinderEnvelopeDifferentiated 1 I f) := by
  funext l ξ
  simp [cylinderEnvelopeDifferentiated, Fin.prod_univ_succ, cylinderEnvelopeEnergySymbol,
    cylinderEnvelopeSymbol, phaseModeDerivative, mul_assoc]

private theorem cylinderEnvelopeDifferentiated_cons_angle {d : ℕ} (I : Fin d → Option Index)
    (f : ModeDensity) :
    cylinderEnvelopeDifferentiated 1 (Fin.cons (some (0 : Index)) I) f =
      angularModeDerivative (cylinderEnvelopeDifferentiated 1 I f) := by
  funext l ξ
  simp [cylinderEnvelopeDifferentiated, Fin.prod_univ_succ, cylinderEnvelopeEnergySymbol,
    cylinderEnvelopeSymbol, angularModeDerivative, mul_assoc]

theorem exists_realEnvelopeMode_liftedMixedJets_le_of_orderTen :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ), 1 ≤ Q →
      ∀ {f : ModeDensity}, (∀ l, Measurable (f l)) →
      ∀ {B : ℝ}, 0 ≤ B →
      eLpNorm (cylinderRescaledMode ε 5 f) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal B →
      ∀ {d : ℕ} (I : Fin d → Option Index), d ≤ 5 →
      let F := cylinderEnvelopeDifferentiated 1 I f
      modeSourceNorm 1 1 F < ⊤ →
      ∀ p : Space3 × ℝ,
        |realEnvelopeMode F p| ≤ K * (ε ^ (10 : ℕ))⁻¹ * B ∧
        |realEnvelopeMode (phaseModeDerivative Q 2 F) p| ≤ K * (ε ^ (10 : ℕ))⁻¹ * Q * B := by
  obtain ⟨K₀,hK₀,hJet⟩ := exists_evalMode_unscaled_jet_le_of_orderTen
  let K := 2 * K₀.toReal
  refine ⟨K,by dsimp only [K]; positivity,?_⟩
  intro ε hε hε₁ Q hQ f hf B hB hCap d I hI F hF p
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  let X := K₀.toReal * (ε ^ (10 : ℕ))⁻¹ * B
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hPrice {m : ℕ} (hm : m ≤ 6) (J : Fin m → Option Index) :
      |realEnvelopeMode (cylinderEnvelopeDifferentiated 1 J f) p| ≤ X := by
    apply abs_realEnvelopeMode_le p hX
    have h := (hJet hε hε₁ hf hm J 0 p.2 p.1).trans (mul_le_mul' le_rfl hCap)
    rwa [← ENNReal.ofReal_toReal hK₀.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by positivity)] at h
  have hOrd : |realEnvelopeMode (phaseModeDerivative 0 2 F) p| ≤ X := by
    rw [← cylinderEnvelopeDifferentiated_cons_space I 2 f]
    exact hPrice (by omega) _
  have hAngle : |realEnvelopeMode (angularModeDerivative F) p| ≤ X := by
    rw [← cylinderEnvelopeDifferentiated_cons_angle I f]
    exact hPrice (by omega) _
  have hm l : Measurable (F l) :=
    cylinderEnvelopeDifferentiated_measurable 1 I hf l
  refine ⟨(hPrice (by omega) I).trans ?_,?_⟩
  · dsimp only [K,X]
    nlinarith [hX]
  · unfold realEnvelopeMode
    rw [evalMode_liftedDerivative_unshifted_eq (f := F) hm hF Q p.2 p.1 2]
    simp only [ite_true,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change |realEnvelopeMode (phaseModeDerivative 0 2 F) p +
      Q * realEnvelopeMode (angularModeDerivative F) p| ≤ _
    calc
      _ ≤ |realEnvelopeMode (phaseModeDerivative 0 2 F) p| +
          Q * |realEnvelopeMode (angularModeDerivative F) p| := by
        simpa only [abs_mul,abs_of_nonneg hQ₀] using
          abs_add_le (realEnvelopeMode (phaseModeDerivative 0 2 F) p)
            (Q * realEnvelopeMode (angularModeDerivative F) p)
      _ ≤ X + Q * X := add_le_add hOrd (mul_le_mul_of_nonneg_left hAngle hQ₀)
      _ ≤ Q * X + Q * X := add_le_add
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ hX) le_rfl
      _ = _ := by dsimp only [K,X]; ring

end QG.Scalar.Geometry.AuxiliaryPrice
