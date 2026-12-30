import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierLongitudinalCoefficientPrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialCharacteristicBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOrdinaryMeanJets

/-! The differentiated principal coefficients multiply only the
undifferentiated lifted velocity and longitudinal gradient rows. -/

noncomputable section
open QG.ScalarModel QG.Canonical
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 3500
set_option maxHeartbeats 1250000

theorem exists_reducedLongitudinal_principal_spatialPrices :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
    ∀ (z : Space3 × ℝ → ReducedComponent → ℝ) (p : Space3 × ℝ) (i : Axis),
    ‖z p‖ < δ → DifferentiableAt ℝ z p →
    (DifferentiableAt ℝ (reducedLongitudinalVelocityCoeff ∘ z) p ∧
      |envelopeLineD (reducedLongitudinalVelocityCoeff ∘ z) p i| ≤ K * ‖envelopeLineD z p i‖) ∧
    (DifferentiableAt ℝ (reducedLongitudinalGradientCoeff ∘ z) p ∧
      |envelopeLineD (reducedLongitudinalGradientCoeff ∘ z) p i| ≤ K * ‖envelopeLineD z p i‖) := by
  obtain ⟨δ,K,hδ,hK,hPrice⟩ := exists_reducedLongitudinalCoefficient_prices
  refine ⟨δ,K,hδ,hK,?_⟩
  intro z p i hSmall hDiff
  obtain ⟨_,_,_,hA,hB,hAd,hBd⟩ := hPrice (z p) hSmall
  have hApply (F : (ReducedComponent → ℝ) → ℝ) (hF : DifferentiableAt ℝ F (z p))
      (hF' : ‖fderiv ℝ F (z p)‖ ≤ K) :
      DifferentiableAt ℝ (F ∘ z) p ∧
        |envelopeLineD (F ∘ z) p i| ≤ K * ‖envelopeLineD z p i‖ := by
    refine ⟨hF.comp p hDiff,?_⟩
    have hd := (hF.hasFDerivAt.comp p hDiff.hasFDerivAt).fderiv
    rw [envelopeLineD, hd, ContinuousLinearMap.comp_apply, ← Real.norm_eq_abs]
    exact ((fderiv ℝ F (z p)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hF' (norm_nonneg _))
  exact ⟨hApply _ (hAd.differentiableAt (by decide)) hA, hApply _ (hBd.differentiableAt (by decide)) hB⟩

/-- The derivative of the actual physical source, the two principal
coefficient terms, the original defect, and the moving row share the
same signed majorant. The two lifted rates in this estimate have only
one lifted derivative each. -/
theorem abs_reducedSpatialLongitudinal_inhomogeneity_le
    (z : Space3 × ℝ → ReducedComponent → ℝ) (p : Space3 × ℝ) (i : Axis)
    (R E : Space3 × ℝ → ℝ) {μ Q L K A C D J B Mv Mg β g : ℝ}
    (hμ : 0 ≤ μ) (hQ : 0 < Q) (hL : 0 ≤ L) (hLμ : L * μ ≤ 1)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (_hC : 0 ≤ C) (hD : 0 ≤ D) (hJ : 0 ≤ J) (hB : 0 ≤ B)
    (hR : |envelopeLineD R p i| ≤ A * μ)
    (hE : |envelopeLineD E p i| ≤ D * μ)
    (hz : ‖envelopeLineD z p i‖ ≤ B + L * μ / Q)
    (hZV : |envelopeLineD (reducedLongitudinalVelocityCoeff ∘ z) p i| ≤ K * ‖envelopeLineD z p i‖)
    (hZG : |envelopeLineD (reducedLongitudinalGradientCoeff ∘ z) p i| ≤ K * ‖envelopeLineD z p i‖)
    (hMv : |Mv| ≤ C * Q * μ) (hMg : |Mg| ≤ C * Q * μ)
    (hβ : |β| ≤ J * μ) (hg : |g| ≤ L * μ) :
    |(envelopeLineD (reducedLongitudinalVelocityCoeff ∘ z) p i * Mv +
       envelopeLineD (reducedLongitudinalGradientCoeff ∘ z) p i * Mg) +
       envelopeLineD R p i + envelopeLineD E p i + β * g| ≤
       (A + D + J + 2 * (max K C) ^ 2) * μ + 2 * (max K C) ^ 2 * Q * μ * B := by
  let U := max K C
  have hU : 0 ≤ U := hK.trans (le_max_left _ _)
  have hF {d : ℝ} (hd : |d| ≤ K * ‖envelopeLineD z p i‖) :
      |d| ≤ U * (B + L * μ / Q) := hd.trans
        (mul_le_mul (le_max_left _ _) hz (norm_nonneg _) hU)
  have hG {m : ℝ} (hm : |m| ≤ C * Q * μ) : |m| ≤ U * Q * μ :=
    hm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ.le) hμ)
  have h := abs_reducedSpatialCharacteristic_terms_le hμ hQ hL hLμ hU hA hJ hD hB
    hR (hF hZV) (hF hZG) (hG hMv) (hG hMg) hβ hg hE
  convert h using 2
  ring

end QG.Scalar.Geometry.AuxiliaryPrice
