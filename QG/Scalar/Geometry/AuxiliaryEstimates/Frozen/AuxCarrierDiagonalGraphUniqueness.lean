import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierGlobalOfferReopen
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceInverse
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxTranslationFixedPoint

/-! Uniqueness on one larger contraction ball for two reopened offers. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private periodicResidualDifferenceSize_slope_mul from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxReopenSolve

set_option maxHeartbeats 4000000 in
/-- Fixed-point uniqueness for the subtracted residual. The frozen terms
cancel in the difference, so the radius only needs the slope bound. -/
theorem periodicReopen_graph_eq {s : ℕ} {Q ρ : ℝ} (c : Constants) {r : ℝ≥0}
    {K h₀ w₀ : ℝ≥0∞} (hK : K < ∞) (hh₀ : h₀ < ∞) (hw₀ : w₀ < ∞)
    {a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ}
    (ha : ∀ j, ModeSubstitutionAt s (rateCoefficient c j) r K (a j))
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity}
    (hH : ∀ j l, Measurable (H j l)) (hW : ∀ j l, Measurable (W j l))
    (hNew : ∀ i, modeSourceNorm s 1 (H i) ≤ h₀)
    (hNew₁ : ∀ i, modeSourceNorm s 1 (W i) ≤ w₀)
    (hNew₂ : ∀ i, modeSourceNorm s 2 (W i) ≤ w₀)
    (hEval : ‖(auxFourierNormalization : ℂ)‖ₑ * periodicValueBall h₀ ρ ≤ (r : ℝ≥0∞))
    (hTaylor : 2 * normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) *
      periodicValueBall h₀ ρ) ≤ (r : ℝ≥0∞))
    (hSlope : periodicResidualSlope c s K (periodicValueBall h₀ ρ) (periodicRateBall w₀ ρ) ≤
      (1/2 : ℝ≥0∞))
    {G₀ : AuxiliarySlot → ModeDensity} {F₀ : FluxModes} {z z' : AuxiliaryModeGraph Q}
    (hz : ‖z‖ ≤ ρ) (hz' : ‖z'‖ ≤ ρ)
    (hFix : ∀ j l, graphDensity s (z j) l =ᵐ[volume] residualInverseModes c Q
      (periodicResidualValue c s a H W z - G₀) (periodicResidualFlux s a H W z - F₀) j l)
    (hFix' : ∀ j l, graphDensity s (z' j) l =ᵐ[volume] residualInverseModes c Q
      (periodicResidualValue c s a H W z' - G₀) (periodicResidualFlux s a H W z' - F₀) j l) :
    z = z' := by
  let h := periodicValueBall h₀ ρ
  let w := periodicRateBall w₀ ρ
  let V := affineCarrierValues s H (Q := Q)
  let R := affineCarrierRates s W (Q := Q)
  let G := periodicResidualValue (Q := Q) c s a H W
  let F := periodicResidualFlux (Q := Q) s a H W
  have hh : h < ∞ := ENNReal.add_lt_top.mpr
    ⟨hh₀,ENNReal.mul_lt_top affineValueConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hw : w < ∞ := ENNReal.add_lt_top.mpr
    ⟨hw₀,ENNReal.mul_lt_top affineRateConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hV (u : AuxiliaryModeGraph Q) := affineCarrierValues_measurable (s := s) hH u
  have hR (u : AuxiliaryModeGraph Q) := affineCarrierRates_measurable (s := s) hW u
  have hVb {u : AuxiliaryModeGraph Q} (hu : ‖u‖ ≤ ρ) (i : ValueIndex) :
      modeSourceNorm s 1 (V u i) ≤ h :=
    (affineCarrierValues_bound u i).trans (add_le_add (hNew i) (mul_le_mul_right
      (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hu) _))
  have hRb {u : AuxiliaryModeGraph Q} (hu : ‖u‖ ≤ ρ) {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2)
      (hb : ∀ i, modeSourceNorm s p (W i) ≤ w₀) (i : RateIndex) :
      modeSourceNorm s p (R u i) ≤ w :=
    (affineCarrierRates_bound u i hp).trans (add_le_add (hb i) (mul_le_mul_right
      (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hu) _))
  have hCost (j : AuxiliarySlot) :
      auxModeCost s Q (residualInverseModes c Q (G z - G z') (F z - F z') j) ≤
        (1/2 : ℝ≥0∞) * ‖z-z'‖ₑ := by
    refine (residualInverseDifference_cost c ha (hV z) (hV z') (hR z) (hR z')
      (hVb hz) (hVb hz') (affineCarrierValues_sub_bound H z z') hh hK hw hEval hTaylor
      (hRb hz (Or.inl rfl) hNew₁) (hRb hz (Or.inr rfl) hNew₂)
      (hRb hz' (Or.inl rfl) hNew₁) (hRb hz' (Or.inr rfl) hNew₂)
      (fun i => affineCarrierRates_sub_bound W z z' i (Or.inl rfl))
      (fun i => affineCarrierRates_sub_bound W z z' i (Or.inr rfl)) j).trans ?_
    rw [periodicResidualDifferenceSize_slope_mul]
    exact mul_le_mul_left hSlope _
  have hAE (j : AuxiliarySlot) (l : ℤ) :
      graphDensity s ((z-z') j) l =ᵐ[volume] residualInverseModes c Q (G z-G z') (F z-F z') j l := by
    have he := residualInverseModes_sub c Q (G z-G₀) (G z'-G₀) (F z-F₀) (F z'-F₀)
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at he
    filter_upwards [graphDensity_sub s (z j) (z' j) l,hFix j l,hFix' j l] with ξ h₁ h₂ h₃
    exact (h₁.trans (by rw [h₂,h₃])).trans (by simpa only [Pi.sub_apply] using
      (congrFun (congrFun (congrFun he j) l) ξ))
  have hBound (j : AuxiliarySlot) : ‖(z-z') j‖ ≤ (1/2 : ℝ) * ‖z-z'‖ := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_norm,ENNReal.ofReal_mul (by norm_num),ofReal_norm]
    have he : ENNReal.ofReal (1/2 : ℝ) = (1/2 : ℝ≥0∞) := by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [he]
    exact (enorm_le_auxModeCost_graphDensity s ((z-z') j)).trans
      ((auxModeCost_congr_ae (s := s) (hAE j)).le.trans (hCost j))
  have hNorm : ‖z-z'‖ ≤ (1/2 : ℝ) * ‖z-z'‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr hBound
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))

end QG.Scalar.Geometry.AuxiliaryPrice
