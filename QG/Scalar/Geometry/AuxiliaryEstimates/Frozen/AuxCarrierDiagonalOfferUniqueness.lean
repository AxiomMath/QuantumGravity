import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierDiagonalGraphUniqueness
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferGerms
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderModeUniqueness

/-! Agreement of the same physical offer across two exponent choices. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private rateValueModes_congr rateFluxModes_congr from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxTranslationFixedPoint

set_option maxHeartbeats 5500000 in
/-- The same physical offer fixes the old sources and the cubic correction.
The smaller root radius is contained in the reference contraction ball.
The second source constant only provides finiteness for Fourier uniqueness. -/
theorem eventually_carrierReopening_graph_eq_of_offer_germs (c : Constants)
    {J : ℝ≥0∞} (hJ : J < ∞) {α ξ κ : ℝ} (hξ : ξ ≤ α) (hα : 0 ≤ α)
    (hgap : 3*α < κ) (hκ : κ < 3/2) :
    ∀ᶠ S : ℝ in atTop, ∀ {Q t α' κ' : ℝ} {J' : ℝ≥0∞} {v : CarrierData}
      {Z Z' : ℝ → Development},
      κ' ≤ κ → J' < ∞ → RestartInput S ξ v →
      (∀ θ x, (Z θ).1 =ᶠ[𝓝 (t,x)] (Z' θ).1 ∧ (Z θ).2 =ᶠ[𝓝 (t,x)] (Z' θ).2) →
      ∀ (A : CarrierOfferFourierReopening c S Q α κ J v Z t)
        (A' : CarrierOfferFourierReopening c S Q α' κ' J' v Z' t), A.graph = A'.graph := by
  let C := carrierReopenChart c
  filter_upwards [eventually_carrierReopen_cubicBall c 20 C.bound_finite hJ C.radius_pos
    (ε := 1) zero_lt_one le_rfl hξ hα hgap hκ, eventually_ge_atTop (1 : ℝ)]
    with S hBall hS
  intro Q t α' κ' J' v Z Z' hκ' hJ' hv hGerm A A'
  obtain ⟨_,_,hEval,hTaylor,_,hSlope⟩ := hBall
  let h := carrierOfferValueBudget J S α + carrierRestartBudget c S ξ
  let w := carrierOfferRateBudget J S α + carrierRestartBudget c S ξ
  let H := changedCarrierValues c v A.values
  let W := changedCarrierRates c v A.rates
  let a := fun j => coordinateTaylorCoefficient (C.series j)
  have hf : carrierRestartBudget c S ξ < ∞ :=
    ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top
  have hh : h < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hJ ENNReal.ofReal_lt_top,hf⟩
  have hw : w < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hJ ENNReal.ofReal_lt_top,hf⟩
  have hH (i l) : Measurable (H i l) := (A.values_measurable i l).add (carrierFreeValues_measurable c v i l)
  have hW (i l) : Measurable (W i l) := (A.rates_measurable i l).add (carrierFreeRates_measurable c 0 v i l)
  have hData θ x := offerDensity_of_germs (c := c) (hGerm θ x).1 (hGerm θ x).2
  have hEqV (i : ValueIndex) (l : ℤ) : A'.values i l =ᵐ[volume] A.values i l :=
    evalMode_injective_ae Q (A'.values_measurable i) (A.values_measurable i)
      ((A'.values_bound i).trans_lt (ENNReal.mul_lt_top hJ' ENNReal.ofReal_lt_top))
      ((A.values_bound i).trans_lt (ENNReal.mul_lt_top hJ ENNReal.ofReal_lt_top))
      (fun θ x => (A'.values_readout θ x i).trans
        ((congrArg (fun V => (densityValueOffset V i : ℂ)) (hData θ x).1.symm).trans
          (A.values_readout θ x i).symm)) l
  have hEqW (i : RateIndex) (l : ℤ) : A'.rates i l =ᵐ[volume] A.rates i l :=
    evalMode_injective_ae Q (A'.rates_measurable i) (A.rates_measurable i)
      ((A'.rates_one_bound i).trans_lt (ENNReal.mul_lt_top hJ' ENNReal.ofReal_lt_top))
      ((A.rates_one_bound i).trans_lt (ENNReal.mul_lt_top hJ ENNReal.ofReal_lt_top))
      (fun θ x => (A'.rates_readout θ x i).trans
        ((congrArg (fun W : DensityRates => (W.entry i : ℂ)) (hData θ x).2.symm).trans
          (A.rates_readout θ x i).symm)) l
  have hVal (i l) : affineCarrierValues 20 (changedCarrierValues c v A'.values) A'.graph i l
      =ᵐ[volume] affineCarrierValues 20 H A'.graph i l :=
    ((hEqV i l).add EventuallyEq.rfl).add EventuallyEq.rfl
  have hRate (i l) : affineCarrierRates 20 (changedCarrierRates c v A'.rates) A'.graph i l
      =ᵐ[volume] affineCarrierRates 20 W A'.graph i l :=
    ((hEqW i l).add EventuallyEq.rfl).add EventuallyEq.rfl
  have hValEq : periodicResidualValue c 20 a (changedCarrierValues c v A'.values)
      (changedCarrierRates c v A'.rates) A'.graph = periodicResidualValue c 20 a H W A'.graph :=
    funext (rateValueModes_congr c a hVal hRate)
  have hRateEq : periodicResidualFlux 20 a (changedCarrierValues c v A'.values)
      (changedCarrierRates c v A'.rates) A'.graph = periodicResidualFlux 20 a H W A'.graph :=
    funext fun i => funext fun j => rateFluxModes_congr a hVal hRate (j,i)
  have hOldValEq : rateValueModes c a A'.values A'.rates = rateValueModes c a A.values A.rates :=
    funext (rateValueModes_congr c a hEqV hEqW)
  have hOldRateEq : (fun i j => rateFluxModes a A'.values A'.rates (j,i)) =
      fun i j => rateFluxModes a A.values A.rates (j,i) :=
    funext fun i => funext fun j => rateFluxModes_congr a hEqV hEqW (j,i)
  have hFix' (j l) : graphDensity 20 (A'.graph j) l =ᵐ[volume] residualInverseModes c Q
      (periodicResidualValue c 20 a H W A'.graph - rateValueModes c a A.values A.rates)
      (periodicResidualFlux 20 a H W A'.graph - fun i j => rateFluxModes a A.values A.rates (j,i)) j l := by
    simpa only [A'.coefficients_eq,← show a = (fun j => coordinateTaylorCoefficient
      ((carrierReopenChart c).series j)) from rfl,hValEq,hRateEq,hOldValEq,hOldRateEq] using
      A'.graph_equation j l
  have hRadius : ‖A'.graph‖ ≤ carrierReopenRadius S κ := by
    apply A'.graph_bound.trans
    unfold carrierReopenRadius
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hS hκ') (pow_nonneg (weakScale_nonneg hS) _)) (by norm_num)
  obtain ⟨hV,hW₁,hW₂⟩ := RestartInput_freeBudgets (s := 20) (by decide) c hv
  apply periodicReopen_graph_eq c C.bound_finite hh hw C.substitution hH hW
    (fun i => (modeSourceNorm_add_le 20 le_rfl _ _).trans (add_le_add (A.values_bound i) (hV i)))
    (fun i => (modeSourceNorm_add_le 20 le_rfl _ _).trans (add_le_add (A.rates_one_bound i) (hW₁ i)))
    (fun i => (modeSourceNorm_add_le 20 (by norm_num : (1 : ℝ≥0∞) ≤ 2) _ _).trans
      (add_le_add (A.rates_two_bound i) (hW₂ i)))
    hEval hTaylor hSlope A.graph_bound hRadius _ hFix'
  simpa only [A.coefficients_eq] using A.graph_equation

end QG.Scalar.Geometry.AuxiliaryPrice
