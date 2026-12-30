import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPeriodicWeakFlux
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierHarmonic
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSmallCarrier
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! For the actual canonical initial carrier the priced periodic solve
has a phasewise weak flux identity for every compact test. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

theorem weakScale_tendsto_zero : Tendsto weakScale atTop (𝓝 0) := by
  have h := isLittleO_log_rpow_rpow_atTop (1 / 10) (show (0 : ℝ) < 1 / 2 by norm_num)
  refine h.tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with S hS
  rw [weakScale, show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hS, div_eq_mul_inv, mul_comm]

theorem weakScale_nonneg {S : ℝ} (hS : 1 ≤ S) : 0 ≤ weakScale S :=
  mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hS) _) (Real.rpow_nonneg (Real.log_nonneg hS) _)

/-- The canonical initial solve satisfies the weak value and flux identity
at every phase on physical space with Lebesgue measure. Its Fourier
price and scale cutoff remain uniform in frequency and profile. -/
theorem exists_initialCarrierFourierWeakFlux {s : ℕ} (hs₁ : 1 ≤ s) (hs : s ≤ 45) (c : Constants)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ r : ℝ≥0, 0 < r ∧ ∃ K : ℝ≥0∞, K < ∞ ∧
      ∃ a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ,
        (∀ j, ModeSubstitutionAt s (rateCoefficient c j) r K (a j)) ∧
          ∃ L > 0, ∀ᶠ S in atTop,
            let ρ := L * weakScale S ^ 2
            let b := ENNReal.ofReal ((freeCarrierConstant c).toReal * B * weakScale S)
            (‖(auxFourierNormalization : ℂ)‖ₑ * periodicValueBall b ρ ≤ (r : ℝ≥0∞)) ∧
            (2 * normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) *
              periodicValueBall b ρ) ≤ (r : ℝ≥0∞)) ∧
            ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
              ∃ z ∈ RealAuxiliaryModeGraph s Q, ‖z‖ ≤ ρ ∧
                auxPrice Q s (reconstructedAux Q (fun j => graphDensity s (z j))) (7 * ρ) ∧
                let G := periodicResidualValue c s a (carrierFreeValues c u) (carrierFreeRates c Q u) z
                let F := periodicResidualFlux s a (carrierFreeValues c u) (carrierFreeRates c Q u) z
                let b := fun j => graphDensity s (z j)
                (∀ j l, b j l =ᵐ[volume] residualInverseModes c Q G F j l) ∧
                ∀ (t : ℝ) (j : AuxiliarySlot) (g : Function3), ContDiff ℝ 1 g → HasCompactSupport g →
                  let integrand := fun x => g x * (evalMode Q (G j) t x).re +
                    ∑ i, partialD g i x * (evalMode Q ((flatFluxModes c Q b + F) i j) t x).re
                  Integrable integrand ∧ (∫ x, integrand x) = 0 := by
  obtain ⟨r, hr, K, hK, a, ha⟩ := rateCoefficient_substitutions s c
  let C := (freeCarrierConstant c).toReal * B
  have hC : 0 ≤ C := mul_nonneg ENNReal.toReal_nonneg hB
  obtain ⟨L, hL, δ, hδ, hsmall⟩ := periodicSmallCarrierConditions c s hK hr C hC
  refine ⟨r, hr, K, hK, a, ha, L, hL, ?_⟩
  filter_upwards [weakScale_tendsto_zero.eventually_lt_const hδ,
    weakScale_tendsto_zero.eventually_lt_const zero_lt_one, eventually_ge_atTop (1 : ℝ)]
    with S hS hS₁ hSpos
  let μ := weakScale S
  let b := ENNReal.ofReal (C * μ)
  let ρ := L * μ ^ 2
  have hμ : 0 ≤ μ := weakScale_nonneg hSpos
  obtain ⟨hEval, hTaylor, hCenter, hSlope⟩ := hsmall μ hμ hS
  refine ⟨hEval, hTaylor, ?_⟩
  intro Q u hu
  obtain ⟨hFree, wFree₁, wFree₂⟩ := CarrierInput_freeBudgets hs c hu
  have hb : freeCarrierConstant c * ENNReal.ofReal (B * μ) = b := by
    calc
      _ = ENNReal.ofReal ((freeCarrierConstant c).toReal * (B * μ)) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (freeCarrierConstant_lt_top c).ne]
      _ = b := by rw [← mul_assoc]
  have hFree' (i) : modeSourceNorm s 1 (carrierFreeValues c u i) ≤ b := by
    refine (hFree i).trans (le_trans ?_ hb.le)
    apply mul_le_mul_right
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hB
    exact pow_le_of_le_one hμ hS₁.le (by decide : (2 : ℕ) ≠ 0)
  have hρ : 0 ≤ ρ := mul_nonneg hL.le (sq_nonneg μ)
  have hWV₁ (i) := (wFree₁ i).trans hb.le
  have hWV₂ (i) := (wFree₂ i).trans hb.le
  have hSlope' : periodicResidualSlope c s K (periodicValueBall b ρ) (periodicRateBall b ρ) ≤
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    norm_num [ENNReal.coe_div] at hSlope ⊢
    exact hSlope
  obtain ⟨z, hReal, hz, hPrice, hEq⟩ := exists_periodicAuxiliarySolve c (q := 1 / 2)
    hρ (by norm_num) hK ha (carrierFreeValues_measurable c u) (carrierFreeRates_measurable c Q u)
    (carrierFreeValues_reality c u) (carrierFreeRates_reality c Q u) ENNReal.ofReal_lt_top
    ENNReal.ofReal_lt_top hFree' hWV₁ hWV₂ hEval hTaylor hCenter hSlope'
  have hTaylor' : normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) *
      periodicValueBall b ρ) ≤ (r : ℝ≥0∞) := by
    refine (le_mul_of_one_le_left bot_le (show (1 : ℝ≥0∞) ≤ 2 by norm_num)).trans ?_
    rwa [← mul_assoc]
  obtain ⟨hF, hFM⟩ := periodicResidualFlux_ball_mass c hK ha (carrierFreeValues_measurable c u)
    (carrierFreeRates_measurable c Q u) ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    hFree' hWV₁ hWV₂ hEval hTaylor' hz
  refine ⟨z, hReal, hz, hPrice, hEq, ?_⟩
  intro t j g hg hgK
  exact phasewise_graphFixedPoint_weakFlux hs₁ t hEq j hg hgK hF hFM

end QG.Scalar.Geometry.AuxiliaryPrice
