import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedStationaryOldScalarWeights
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedFourierInputs
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderModeUniqueness
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightFourierSelected
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCanonicalChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedCommutedPhysical
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightSelectedMeanEntrance
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferEntranceCharge
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineADM
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffinePhysicalMatch

/-! The physical phase mean and the exact ADM charges on the same reopened entrance. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 6500
set_option maxHeartbeats 9500000

/-- The charged entrance retains its physical phase mean and all ordinary
source weights on the same reopening graph and a priced old scalar. -/
theorem eventually_exists_carrierFirstFlight_chargedReopening_with_sharpPhaseRates_and_mean_and_source_weights_and_priced_scalar (c : Constants)
    {B η δ α ξ κ : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1)
    (hα : 0 < α) (hξ : ξ ≤ α) (hgap : 3 * α < κ) (hκ : κ < 1 / 2)
    (hδα : 3 * α ≤ δ) :
    ∃ B' K₀ K₁ C D : ℝ, ∃ J Jφ K Jφ' : ℝ≥0∞,
      0 ≤ B' ∧ 0 ≤ K₀ ∧ 0 ≤ K₁ ∧ 0 ≤ C ∧ 0 ≤ D ∧ J < ∞ ∧ Jφ < ∞ ∧ K < ∞ ∧ Jφ' < ∞ ∧
      ∀ᶠ S : ℝ in atTop,
        ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
        ∀ d : CarrierData, CarrierInput S Q B d →
          ∃ (a : ℝ → Aux) (Z : ℝ → Development),
            QG.Canonical.solvesCarrier c Q d a Z ∧ auxPrice Q 12 a (B' * weakScale S ^ 2) ∧
            CarrierEntranceGraph Q S B' a ∧ S ^ (-1 + δ) < 1 ∧
            (∀ θ, Lab.GlobalSlab c (Z θ) (Icc (-2) 5) S B' (S ^ (-1 + δ)) ∧
              ∃ p : QG.ScalarModel.Four, ‖p‖ ≤ K₀ * weakScale S ^ 2 ∧
                Lab.Flight c (Z θ) (Icc (-2) 5) p) ∧
            (∃ E₀ G : ℝ → Development, Z = (fun θ => carrierCanonicalDevelopment (G θ)) ∧
              selectedCarrierEntrance (S := S) (Q := Q) (carrierStationaryWindow c B hB) d = some (a,E₀) ∧
              CarrierWholeSpaceSlab c 7 E₀ G) ∧
            ∀ t ∈ Icc (-2 : ℝ) 5, ∀ v, RestartInput S ξ v →
              ∃ R : CarrierOfferFourierReopening c S Q α κ J v Z t,
                ((∀ m j, modeSourceNorm m 1 (R.values j) < ∞) ∧
                  (∀ m j, modeSourceNorm m 1 (R.rates j) < ∞) ∧
                  (∀ m j, modeSourceNorm m 2 (R.rates j) < ∞)) ∧
                (∃ φ₀ : ModeDensity, (∀ l, Measurable (φ₀ l)) ∧
                  (∀ m, modeSourceNorm m 1 φ₀ < ∞) ∧
                  modeSourceNorm 20 1 φ₀ ≤ Jφ' * ENNReal.ofReal (S^α * weakScale S^2) ∧
                  ∀ θ x, evalMode Q φ₀ θ x = ((Z θ).2 (t,x) : ℂ)) ∧
                (∀ θ, let Z₀ := Z θ
                  let H₀ := fun x => offerDensityValues Z₀ (t,x)
                  let D₀ := fun x => offerDensityRates c Z₀ (t,x)
                  let φ₀ := fun x => Z₀.2 (t,x)
                  let H₁ := reopenedOfferValues c v Z₀ t (R.auxiliary θ)
                  let D₁ := reopenedOfferRates c v Z₀ t (R.auxiliary θ)
                  let φ₁ := reopenedOfferScalar v Z₀ t
                  RegularOfferDensity c H₀ D₀ φ₀ ∧ RegularOfferDensity c H₁ D₁ φ₁ ∧
                  (fieldsOfOfferDensity c H₀ D₀ φ₀).AdmEquations c ProperChange.slicePotentials ∧
                  (fieldsOfOfferDensity c H₁ D₁ φ₁).AdmEquations c ProperChange.slicePotentials ∧
                  OfferGeneratorGaugeRatesEqual (offerGenerator c H₀ D₀ φ₀)
                    (offerGenerator c H₁ D₁ φ₁)) ∧
                ∀ τ, ∃ E : CarrierReopenedFourierEntrance c Q t τ v Z R.auxiliary
                  (K * reopenedFourierValueBudget c J Jφ S α ξ κ)
                  (K * reopenedFourierRateBudget c J S α ξ κ),
                  (∀ θ x (k : ReducedRate),
                    |d4 (carrierField (E.extension θ) k.2) k.1 (τ,x)| ≤ C * weakScale S ∧
                    ∃ D, HasDerivAt (fun φ => d4 (carrierField (E.extension φ) k.2) k.1 (τ,x)) D θ ∧
                      |D| ≤ C * weakScale S) ∧
                  (∀ j x i (n : ℕ), n ≤ 11 →
                    ‖iteratedDeriv n (fun s : ℝ => (carrierPhaseMean (2 * Real.pi)
                      (fun θ => d4 (carrierField (E.extension θ) j) 0 (τ, x + s • axis i)) : ℂ)) 0‖ ≤
                    D * (S ^ α * weakScale S ^ 2)) ∧
                  ∀ θ (p : QG.ScalarModel.Four), Lab.Flight c (Z θ) (Icc (-2) 5) p →
                    ‖p‖ ≤ K₀ * weakScale S ^ 2 →
                    ∃ q : QG.ScalarModel.Four, Lab.EndCharge c (E.extension θ) τ q ∧
                      ‖q‖ ≤ (K₀ + K₁) * weakScale S ^ 2 ∧
                      |q.1 - p.1| ≤ K₁ * weakScale S ^ 3 * S ^ δ ∧
                      ‖q - p‖ ≤ K₁ * weakScale S ^ 3 * S ^ (3 * α : ℝ) := by
  obtain ⟨P⟩ := exists_reducedTaylorData c
  obtain ⟨M⟩ := exists_reducedMassTaylor
  let W := carrierStationaryWindow c B hB
  have hα₁ : α < 1/6 := by linarith
  have hη₀ : 0 < α/2 := by positivity
  obtain ⟨B',K₀,C,J,Jφ,K,hB',hK₀,hC,hJ,hJφ,hK,hFlight⟩ :=
    eventually_exists_carrierFirstFlight_fourierReopen_with_sharpPhaseRates_of_stationaryWindow
      c P M hB W hη hηδ hδ hα hξ hgap (hκ.trans (by norm_num))
  obtain ⟨_,B₀,_,hB₀,hCompare⟩ :=
    exists_eventually_carrierAffineUncut_with_mean_entrance_of_stationaryWindow
      c P M hB W (ρ := 7) (T := 8) (by norm_num) (by norm_num) hη₀
  have hADM := eventually_carrierAffine_adm_of_ordinary_fortyFour hB₀ hη₀.le
    (show α/2 < 1 by linarith)
  obtain ⟨D,hD,hMean⟩ := exists_eventually_reopened_physical_mean_derivatives
    P M hJ hB₀ (ρ := 7) (η := α/2) (β := α) (α := α) (by norm_num) hη₀.le
      (by linarith) (by linarith) le_rfl hξ hκ
  obtain ⟨K₁,hK₁,hCharge⟩ := eventually_carrierReopenedFourierEntrance_endCharge c
    (B := K₀) hJ (η := α) le_rfl hξ hα.le hα₁ hκ hδα
  obtain ⟨L,hL,hLoss⟩ := exists_developedSource_cylinderL2_constant
  let Jφ' := ENNReal.ofReal B₀ + L
  have hJφ' : Jφ' < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,hL⟩
  refine ⟨B',K₀,K₁,C,D,J,Jφ,K,Jφ',hB',hK₀,hK₁,hC,hD,hJ,hJφ,hK,hJφ',?_⟩
  have hWeights := eventually_carrierReopening_source_weights_of_selected_affine
    c P M hB₀ hη₀.le (show α/2 < 1 by linarith) W
  have hRates := eventually_carrierAffineUncutComparison_allOrder_rates_of_selected P M hB₀ W
  filter_upwards [hFlight,hCompare,hADM,hMean,hCharge,hWeights,hRates,eventually_ge_atTop (1 : ℝ)]
    with S hFlight hCompare hADM hMean hCharge hWeights hRates hS
  intro Q hSQ hQ d hd
  obtain ⟨a,E₀,F,hSelect,hSlab,hSolves,hAux,hGraph,hSmall,hFlight,hOffers⟩ := hFlight Q hSQ hQ d hd
  obtain ⟨a',E₁,a₁,v₀,V,G,U,u,_,_,hTrace,hSelect',hPrices,hComparison,hOrd,_,hSlow,hCutOrd⟩ :=
    hCompare Q hSQ hQ d hd
  have hSame : E₀.development = E₁.development :=
    congrArg Prod.snd (Option.some.inj (hSelect.symm.trans hSelect'))
  have hPrice₀ j := (modeSourceNorm_order_mono (by decide : 0 ≤ 44) 1 _).trans (hPrices.valuePrice j)
  have hADM₁ := hADM U hPrices.valueSymm hPrice₀ hOrd
  have hAffine := hComparison.wholeSpace_of_entrance E₁ (by norm_num)
    hPrices.valueReality hPrices.gradient hPrices.valueRep hPrices.rateRep hTrace hADM₁
  let Z (θ : ℝ) := carrierCanonicalDevelopment (F θ)
  refine ⟨a,Z,hSolves,hAux,hGraph,hSmall,hFlight,⟨E₀.development,F,rfl,hSelect,hSlab⟩,?_⟩
  intro t ht v hv
  have hTime : t+1 ∈ Ioo (-7 : ℝ) 7 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hGerm (θ : ℝ) (x : Space3) (j : ReducedComponent) :
      carrierField (Z θ) j =ᶠ[𝓝 ((t,x) : ScalarModel.Four)] carrierField (U.canonicalDevelopment θ) j := by
    have hg := hSlab.germs_of_common_entrance (by norm_num) (hSame.symm ▸ hAffine)
      θ (t+1,x) ⟨hTime,mem_univ _⟩
    have hMove : Tendsto (fun p : ScalarModel.Four => (p.1+1,p.2)) (𝓝 (t,x)) (𝓝 (t+1,x)) :=
      ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousAt
    cases j with
    | inl ij =>
      exact (hg.1.comp_tendsto hMove).fun_comp (fun g : Tensor => g ij.1 ij.2 - flat4 ij.1 ij.2)
    | inr j => exact hg.2.comp_tendsto hMove
  have hRateFinite : K * reopenedFourierRateBudget c J S α ξ κ < ∞ :=
    ENNReal.mul_lt_top hK (ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hJ ENNReal.ofReal_lt_top,
          ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top⟩,
        ENNReal.mul_lt_top affineRateConstant_lt_top ENNReal.ofReal_lt_top⟩)
  obtain ⟨R,hInit,hRead⟩ := hOffers t ht v hv
  have hSource := hWeights hSQ (by norm_num) hd hComparison E₁ hSelect' hTrace hPrices
    hOrd hADM₁ hAffine (hSame ▸ hSlab) hTime R hJ
  have hScalarGerm (θ : ℝ) (x : Space3) :=
    (hAffine.germs_of_common_entrance (by norm_num) (hSame ▸ hSlab) θ (t+1,x)
      ⟨hTime,mem_univ _⟩).2
  obtain ⟨φ₀,hφm,hφHigh,hφRead⟩ := U.oldScalar_source_weights_of_rates (by norm_num) hTime
    (hPrices.valueReality (.inr ())) (hPrices.value_weights_of_selected W E₁ hSelect' hTrace (.inr ()))
    (hRates hSQ (by norm_num) hd E₁ hSelect' hTrace hPrices hComparison) hScalarGerm
  have hTime' := Ioo_subset_Icc_self hTime
  have hValue20 := (modeSourceNorm_order_mono (by decide : 20 ≤ 44) 1 _).trans
    (hPrices.valuePrice (.inr ()))
  obtain ⟨φ,hφm',hφLow,hφRead'⟩ := carrierUncut_offerScalarMode U hTime'
    (fun s _ hf => hLoss s hf) (hPrices.valueReality (.inr ())) hValue20
    (hOrd.increment _ hTime' (.inr ()))
  have hφFinite : modeSourceNorm 20 1 φ < ∞ := hφLow.trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.mul_lt_top hL ENNReal.ofReal_lt_top⟩)
  have hφEq := evalMode_injective_ae Q hφm hφm' (hφHigh 20) hφFinite fun θ x =>
    (hφRead θ x).trans ((hφRead' θ x).trans (congrArg Complex.ofReal (hScalarGerm θ x).eq_of_nhds)).symm
  have hφPrice : modeSourceNorm 20 1 φ₀ ≤ Jφ' * ENNReal.ofReal (S^α * weakScale S^2) := by
    rw [modeSourceNorm_congr_ae hφEq]
    apply hφLow.trans
    rw [show Jφ' = ENNReal.ofReal B₀ + L from rfl, add_mul, ← ENNReal.ofReal_mul hB₀]
    apply add_le_add
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (sq_nonneg (weakScale S)) (Real.one_le_rpow hS hα.le)) hB₀)
    · have hExponent : α / 2 ≤ α := by linarith
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hS hExponent)
          (sq_nonneg (weakScale S)))) L
  refine ⟨R,hSource,⟨φ₀,hφm,hφHigh,hφPrice,hφRead⟩,hRead,fun τ => ?_⟩
  obtain ⟨E,hSharp⟩ := hInit τ
  refine ⟨E,hSharp (hκ.trans (by norm_num)),?_,fun θ p hF hP => ?_⟩
  · exact hMean hPrices hComparison hOrd hCutOrd hSlow hTime hv R E hRateFinite hGerm
      (hSlab.canonical_oldOffer_hasDensityCauchyJet hTime)
  · obtain ⟨hReg₀,hReg₁,hC₀,hC₁,_⟩ := hRead θ
    exact hCharge Q v Z t hv R E θ hReg₀ hReg₁ hC₀ hC₁ ht hF hP

end QG.Scalar.Geometry.AuxiliaryPrice
