import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierRestartAddition
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxReopenSolve
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceMoments

/-! Apply the reopening solver to the developed source and to its
zero-harmonic changed slice. The residual subtracts the original rates. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Scalar.Geometry
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private valueCorrection rateCorrection from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxAffineCarrier

def changedCarrierValues (c : Constants) (v : CarrierData) (H₀ : ValueIndex → ModeDensity) :
    ValueIndex → ModeDensity := fun i => H₀ i + carrierFreeValues c v i

def changedCarrierRates (c : Constants) (v : CarrierData) (W₀ : RateIndex → ModeDensity) :
    RateIndex → ModeDensity := fun i => W₀ i + carrierFreeRates c 0 v i

private theorem affineAuxJetMode_zero (s : ℕ) (Q : ℝ) (j : AuxiliaryJet) (l : ℤ) :
    affineAuxJetMode s (0 : AuxiliaryModeGraph Q) j l =ᵐ[volume] 0 := by
  have h := Lp.coeFn_zero (E := ℂ) (p := 1) (μ := (volume : Measure Space3))
  rcases j with j | ⟨j,k⟩
  · filter_upwards [h] with ξ hξ
    change ((auxModeWeight s l ξ : ℂ)⁻¹) *
      (0 : Lp ℂ 1 (volume : Measure Space3)) ξ = 0
    rw [hξ, Pi.zero_apply, mul_zero]
  · filter_upwards [h] with ξ hξ
    change auxModeMultiplier Q k l ξ * (((auxModeWeight s l ξ : ℂ)⁻¹) *
      (0 : Lp ℂ 1 (volume : Measure Space3)) ξ) = 0
    rw [hξ, Pi.zero_apply, mul_zero, mul_zero]

private theorem valueCorrection_zero (s : ℕ) (Q : ℝ) (i : ValueIndex) (l : ℤ) :
    valueCorrection s (0 : AuxiliaryModeGraph Q) i l =ᵐ[volume] 0 := by
  have h : ∀ᵐ ξ ∂volume, ∀ j : AuxiliarySlot,
      affineAuxJetMode s (0 : AuxiliaryModeGraph Q) (.inl j) l ξ = 0 :=
    eventually_all.mpr (fun j => affineAuxJetMode_zero s Q (.inl j) l)
  filter_upwards [h] with ξ hξ
  simp only [valueCorrection, Finset.sum_apply, hξ, mul_zero, Finset.sum_const_zero, Pi.zero_apply]

private theorem rateCorrection_zero (s : ℕ) (Q : ℝ) (i : RateIndex) (l : ℤ) :
    rateCorrection s (0 : AuxiliaryModeGraph Q) i l =ᵐ[volume] 0 := by
  have h : ∀ᵐ ξ ∂volume, ∀ j : AuxiliarySlot × Axis,
      affineAuxJetMode s (0 : AuxiliaryModeGraph Q) (.inr j) l ξ = 0 :=
    eventually_all.mpr (fun j => affineAuxJetMode_zero s Q (.inr j) l)
  filter_upwards [h] with ξ hξ
  simp only [rateCorrection, Finset.sum_apply, hξ, mul_zero, Finset.sum_const_zero, Pi.zero_apply]

/-- The changed-slice source uses the old developed fields on both sides.
The contraction centre sees exactly the low-harmonic additions. -/
theorem exists_developedCarrierReopen {s : ℕ} (hs : s ≤ 25) {Q ρ : ℝ}
    (c : Constants) {q r : ℝ≥0} (hρ : 0 ≤ ρ) (hq : q < 1)
    {K : ℝ≥0∞} (hK : K < ∞)
    {a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ}
    (ha : ∀ j, ModeSubstitutionAt s (rateCoefficient c j) r K (a j))
    {S δ : ℝ} {v : CarrierData} (hv : RestartInput S δ v)
    (H₀ : ValueIndex → ModeDensity) (W₀ : RateIndex → ModeDensity)
    (hHm : ∀ i l, Measurable (H₀ i l)) (hWm : ∀ i l, Measurable (W₀ i l))
    (hHr : ∀ i, ModeConjugateSymmetric (H₀ i)) (hWr : ∀ i, ModeConjugateSymmetric (W₀ i))
    {h w : ℝ≥0∞} (hh : h < ∞) (hw : w < ∞)
    (hV : ∀ i, modeSourceNorm s 1 (H₀ i) ≤ h)
    (hW₁ : ∀ i, modeSourceNorm s 1 (W₀ i) ≤ w)
    (hW₂ : ∀ i, modeSourceNorm s 2 (W₀ i) ≤ w)
    (hSmall :
      let b := freeCarrierConstant c * ENNReal.ofReal (weakScale S ^ 2 * S ^ δ)
      let h₀ := h + b
      let w₀ := w + b
      ‖(auxFourierNormalization : ℂ)‖ₑ * periodicValueBall h₀ ρ ≤ (r : ℝ≥0∞) ∧
      2 * normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) *
        periodicValueBall h₀ ρ) ≤ (r : ℝ≥0∞) ∧
      periodicResidualDifferenceSize c s K h₀ w₀ b b ≤ ENNReal.ofReal ((1 - (q : ℝ)) * ρ) ∧
      periodicResidualSlope c s K (periodicValueBall h₀ ρ) (periodicRateBall w₀ ρ) ≤ (q : ℝ≥0∞)) :
    ∃ z ∈ RealAuxiliaryModeGraph s Q, ‖z‖ ≤ ρ ∧
      auxPrice Q s (reconstructedAux Q (fun j => graphDensity s (z j))) (7 * ρ) ∧
      ∀ j l, graphDensity s (z j) l =ᵐ[volume]
        residualInverseModes c Q
          (periodicResidualValue c s a (changedCarrierValues c v H₀) (changedCarrierRates c v W₀) z -
            rateValueModes c a H₀ W₀)
          (periodicResidualFlux s a (changedCarrierValues c v H₀) (changedCarrierRates c v W₀) z -
            fun i j => rateFluxModes a H₀ W₀ (j,i)) j l := by
  let b := freeCarrierConstant c * ENNReal.ofReal (weakScale S ^ 2 * S ^ δ)
  have hb := ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) (ENNReal.ofReal_lt_top
    (r := weakScale S ^ 2 * S ^ δ))
  obtain ⟨hQ,hP₁,hP₂⟩ := RestartInput_freeBudgets hs c hv
  obtain ⟨hEval,hTaylor,hCenter,hSlope⟩ := hSmall
  refine exists_periodicAuxiliaryReopen c hρ hq hK ha
    (fun i l => (hHm i l).add (carrierFreeValues_measurable c v i l)) hHm
    (fun i l => (hWm i l).add (carrierFreeRates_measurable c 0 v i l)) hWm
    (fun i => modeConjugateSymmetric_add (hHr i) (carrierFreeValues_reality c v i)) hHr
    (fun i => modeConjugateSymmetric_add (hWr i) (carrierFreeRates_reality c 0 v i)) hWr
    (ENNReal.add_lt_top.mpr ⟨hh,hb⟩) (ENNReal.add_lt_top.mpr ⟨hw,hb⟩) hb hb
    (fun i => (modeSourceNorm_add_le s le_rfl _ _).trans (add_le_add (hV i) (hQ i)))
    (fun i => (hV i).trans (le_add_of_nonneg_right bot_le))
    (fun i => (modeSourceNorm_add_le s le_rfl _ _).trans (add_le_add (hW₁ i) (hP₁ i)))
    (fun i => (modeSourceNorm_add_le s (by norm_num : (1 : ℝ≥0∞) ≤ 2) _ _).trans
      (add_le_add (hW₂ i) (hP₂ i)))
    (fun i => (hW₁ i).trans (le_add_of_nonneg_right bot_le))
    (fun i => (hW₂ i).trans (le_add_of_nonneg_right bot_le))
    ?_ ?_ ?_ hEval hTaylor hCenter hSlope
  · intro i
    have he (l : ℤ) : (affineCarrierValues s (changedCarrierValues c v H₀)
        (0 : AuxiliaryModeGraph Q) i - H₀ i) l =ᵐ[volume] carrierFreeValues c v i l := by
      filter_upwards [valueCorrection_zero s Q i l] with ξ hξ
      simp only [affineCarrierValues, changedCarrierValues, Pi.add_apply, Pi.sub_apply, hξ,
        Pi.zero_apply, add_zero, add_sub_cancel_left]
    rw [modeSourceNorm_congr_ae he]
    exact hQ i
  · have he (i : RateIndex) (l : ℤ) : (affineCarrierRates s (changedCarrierRates c v W₀)
        (0 : AuxiliaryModeGraph Q) i - W₀ i) l =ᵐ[volume] carrierFreeRates c 0 v i l := by
      filter_upwards [rateCorrection_zero s Q i l] with ξ hξ
      simp only [affineCarrierRates, changedCarrierRates, Pi.add_apply, Pi.sub_apply, hξ,
        Pi.zero_apply, add_zero, add_sub_cancel_left]
    intro i
    rw [modeSourceNorm_congr_ae (he i)]
    exact hP₁ i
  · intro i
    have he (l : ℤ) : (affineCarrierRates s (changedCarrierRates c v W₀)
        (0 : AuxiliaryModeGraph Q) i - W₀ i) l =ᵐ[volume] carrierFreeRates c 0 v i l := by
      filter_upwards [rateCorrection_zero s Q i l] with ξ hξ
      simp only [affineCarrierRates, changedCarrierRates, Pi.add_apply, Pi.sub_apply, hξ,
        Pi.zero_apply, add_zero, add_sub_cancel_left]
    rw [modeSourceNorm_congr_ae he]
    exact hP₂ i

theorem changedCarrier_allWeights {S δ : ℝ} (c : Constants) {v : CarrierData}
    (hv : RestartInput S δ v) (H₀ : ValueIndex → ModeDensity) (W₀ : RateIndex → ModeDensity)
    (hV : ∀ s i, modeSourceNorm s 1 (H₀ i) < ∞)
    (hW₁ : ∀ s i, modeSourceNorm s 1 (W₀ i) < ∞)
    (hW₂ : ∀ s i, modeSourceNorm s 2 (W₀ i) < ∞) :
    (∀ s i, modeSourceNorm s 1 (changedCarrierValues c v H₀ i) < ∞) ∧
    (∀ s i, modeSourceNorm s 1 (changedCarrierRates c v W₀ i) < ∞) ∧
    (∀ s i, modeSourceNorm s 2 (changedCarrierRates c v W₀ i) < ∞) :=
  ⟨fun s i => (modeSourceNorm_add_le s le_rfl _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hV s i,(RestartInput_freeModes_allWeights c hv s 1).1 i⟩),
    fun s i => (modeSourceNorm_add_le s le_rfl _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hW₁ s i,(RestartInput_freeModes_allWeights c hv s 1).2 i⟩),
    fun s i => (modeSourceNorm_add_le s (by norm_num : (1 : ℝ≥0∞) ≤ 2) _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hW₂ s i,(RestartInput_freeModes_allWeights c hv s 2).2 i⟩)⟩

end QG.Scalar.Geometry.AuxiliaryPrice
