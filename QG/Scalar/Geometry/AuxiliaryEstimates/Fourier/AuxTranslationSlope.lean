import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxTranslationSmoothness
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxReopenSolve

/-! Translating the profiles preserves their price. The original
contraction estimate applies in the entire graph ball for each translate. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

set_option maxHeartbeats 1300000

private theorem physicalTranslateModes_measurable' (Q : ℝ) (x : Space3) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (l : ℤ) :
    Measurable (physicalTranslateModes Q x f l) := by
  have h : Continuous (fun k : Space3 => cis ((l : ℝ) * (Q * x 2) + ⟪k,x⟫_ℝ)) := by
    unfold cis
    fun_prop
  exact h.measurable.mul (hf l)

private theorem physicalTranslateModes_norm (Q : ℝ) (x : Space3) (s : ℕ) (p : ℝ≥0∞)
    {f : ModeDensity} (hf : ∀ l, Measurable (f l)) :
    modeSourceNorm s p (physicalTranslateModes Q x f) = modeSourceNorm s p f := by
  unfold modeSourceNorm
  apply tsum_congr
  intro l
  apply eLpNorm_congr_norm_ae
    (weightedMode_measurable (physicalTranslateModes_measurable' Q x hf l).aestronglyMeasurable)
    (weightedMode_measurable (hf l).aestronglyMeasurable)
  exact .of_forall fun k => by
    simp only [weightedMode, physicalTranslateModes, cis, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

/-- Uniform Lipschitz control of the translated update on the full modal
ball. Reality of the data is used for the real fixed point, while the
slope estimate holds on the entire graph where the implicit map acts. -/
theorem translatedPeriodicUpdate_ball_bounds {s : ℕ} {Q ρ : ℝ}
    (c : Constants) {q r : ℝ≥0} {K : ℝ≥0∞} (hK : K < ∞)
    {a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ}
    (ha : ∀ j, ModeSubstitutionAt s (rateCoefficient c j) r K (a j))
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity} {h₀ w₀ : ℝ≥0∞}
    (hH : ∀ j l, Measurable (H j l)) (hW : ∀ j l, Measurable (W j l))
    (h₀f : h₀ < ∞) (w₀f : w₀ < ∞)
    (hFree : ∀ i, modeSourceNorm s 1 (H i) ≤ h₀)
    (wFree₁ : ∀ i, modeSourceNorm s 1 (W i) ≤ w₀) (wFree₂ : ∀ i, modeSourceNorm s 2 (W i) ≤ w₀)
    (hEval : ‖(auxFourierNormalization : ℂ)‖ₑ * periodicValueBall h₀ ρ ≤ (r : ℝ≥0∞))
    (hTaylor : 2 * normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) *
      periodicValueBall h₀ ρ) ≤ (r : ℝ≥0∞))
    (hSlope : periodicResidualSlope c s K (periodicValueBall h₀ ρ) (periodicRateBall w₀ ρ) ≤ (q : ℝ≥0∞))
    (x : Space3) :
    LipschitzOnWith q (fun z => translatedPeriodicUpdate (Q := Q) s c a H W (x, z))
      (Metric.closedBall (0 : AuxiliaryModeGraph Q) ρ) ∧
    ∀ z : AuxiliaryModeGraph Q, ‖z‖ ≤ ρ → ∀ j,
      auxModeCost s Q (residualInverseModes c Q
        (periodicResidualValue c s a (fun i => physicalTranslateModes Q x (H i))
          (fun i => physicalTranslateModes Q x (W i)) z)
        (periodicResidualFlux s a (fun i => physicalTranslateModes Q x (H i))
          (fun i => physicalTranslateModes Q x (W i)) z) j) < ∞ := by
  let H' (i : ValueIndex) := physicalTranslateModes Q x (H i)
  let W' (i : RateIndex) := physicalTranslateModes Q x (W i)
  let h := periodicValueBall h₀ ρ
  let w := periodicRateBall w₀ ρ
  let V := affineCarrierValues s H' (Q := Q)
  let R := affineCarrierRates s W' (Q := Q)
  let G := periodicResidualValue (Q := Q) c s a H' W'
  let F := periodicResidualFlux (Q := Q) s a H' W'
  have hH' (i : ValueIndex) := physicalTranslateModes_measurable' Q x (hH i)
  have hW' (i : RateIndex) := physicalTranslateModes_measurable' Q x (hW i)
  have hVm (z : AuxiliaryModeGraph Q) := affineCarrierValues_measurable (s := s) hH' z
  have hRm (z : AuxiliaryModeGraph Q) := affineCarrierRates_measurable (s := s) hW' z
  have hhf : h < ∞ := ENNReal.add_lt_top.mpr ⟨h₀f,
    ENNReal.mul_lt_top affineValueConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hwf : w < ∞ := ENNReal.add_lt_top.mpr ⟨w₀f,
    ENNReal.mul_lt_top affineRateConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hVb {z : AuxiliaryModeGraph Q} (hz : ‖z‖ ≤ ρ) (i : ValueIndex) :
      modeSourceNorm s 1 (V z i) ≤ h := by
    refine (affineCarrierValues_bound z i).trans (add_le_add ?_ (mul_le_mul_right
      (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hz) _))
    rw [physicalTranslateModes_norm Q x s 1 (hH i)]
    exact hFree i
  have hRb {z : AuxiliaryModeGraph Q} (hz : ‖z‖ ≤ ρ) {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2)
      (hb : ∀ i, modeSourceNorm s p (W i) ≤ w₀) (i : RateIndex) :
      modeSourceNorm s p (R z i) ≤ w := by
    refine (affineCarrierRates_bound z i hp).trans (add_le_add ?_ (mul_le_mul_right
      (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hz) _))
    rw [physicalTranslateModes_norm Q x s p (hW i)]
    exact hb i
  have hShort : normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) * h) ≤ (r : ℝ≥0∞) := by
    refine (le_mul_of_one_le_left bot_le (show (1 : ℝ≥0∞) ≤ 2 by norm_num)).trans ?_
    rwa [← mul_assoc]
  have hc {z : AuxiliaryModeGraph Q} (hz : ‖z‖ ≤ ρ) (j : AuxiliarySlot) :
      auxModeCost s Q (residualInverseModes c Q (G z) (F z) j) < ∞ := by
    obtain ⟨h₁, h₂, hInf, hF₁, hF₂⟩ := rateResidualBudgets c ha (hVm z) (hRm z)
      (hVb hz) hhf hEval hShort (hRb hz (Or.inl rfl) wFree₁) (hRb hz (Or.inr rfl) wFree₂)
    refine (residualInverseCost (rateValueModes_measurable c a (hVm z) (hRm z))
      (fun i j => rateFluxModes_measurable a (hVm z) (hRm z) (j,i)) h₁ h₂ hInf hF₁ hF₂ j).trans_lt ?_
    have hKh := ENNReal.mul_lt_top hK hhf
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (residualValueInverseConstant_lt_top c)
        (ENNReal.mul_lt_top (valueResidualConstant_lt_top c s hKh) (ENNReal.mul_lt_top hwf hwf)),
      ENNReal.mul_lt_top (residualFluxInverseConstant_lt_top c)
        (ENNReal.mul_lt_top (fluxResidualConstant_lt_top s) (ENNReal.mul_lt_top hKh hwf))⟩
  have hT {z : AuxiliaryModeGraph Q} (hz : ‖z‖ ≤ ρ) :
      translatedPeriodicUpdate s c a H W (x, z) = residualInverseGraph c (G z) (F z) (hc hz) :=
    dite_eq_left (hc hz)
  refine ⟨?_, fun z hz => hc hz⟩
  intro z hz z' hz'
  have hz₀ : ‖z‖ ≤ ρ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  have hz₀' : ‖z'‖ ≤ ρ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz'
  dsimp only
  rw [hT hz₀, hT hz₀', edist_eq_enorm_sub, edist_eq_enorm_sub]
  apply residualInverseGraph_sub_norm_le c (hc hz₀) (hc hz₀')
    (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top)
  intro j
  let D := ‖z - z'‖ₑ
  refine (residualInverseDifference_cost c ha (hVm z) (hVm z') (hRm z) (hRm z')
    (hVb hz₀) (hVb hz₀') (affineCarrierValues_sub_bound H' z z') hhf hK hwf hEval hTaylor
    (hRb hz₀ (Or.inl rfl) wFree₁) (hRb hz₀ (Or.inr rfl) wFree₂)
    (hRb hz₀' (Or.inl rfl) wFree₁) (hRb hz₀' (Or.inr rfl) wFree₂)
    (fun i => affineCarrierRates_sub_bound W' z z' i (Or.inl rfl))
    (fun i => affineCarrierRates_sub_bound W' z z' i (Or.inr rfl)) j).trans ?_
  calc
    _ = periodicResidualSlope c s K h w * D := by
      unfold periodicResidualDifferenceSize periodicResidualSlope D
      ring
    _ ≤ _ := mul_le_mul_left hSlope D

end QG.Scalar.Geometry.AuxiliaryPrice
