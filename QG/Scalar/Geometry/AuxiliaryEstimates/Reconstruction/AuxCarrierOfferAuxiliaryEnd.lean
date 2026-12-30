import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferDilatedLoad
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferSourceEnd
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferSharpValues
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierGlobalOfferReopen
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferRatePrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialFinite

/-! The original reopened Fourier graph receives the sharp Newton values. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian
open scoped ContDiff Topology ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private densityValuePerturbation_shiftJet
  from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferDilatedLoad
open private slotValueMap slotValueMap_norm_le_of_bounds
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedLoad
open private jetRateEntry_expand from QG.Scalar.Geometry.Dirichlet.RateContraction

/-- At a fixed phase the literal graph has the same homogeneous spatial
bounds as the original entrance, before any sharp exterior bootstrap. -/
theorem CarrierOfferFourierReopening.auxiliary_spatial_energy {c S Q η κ J v Z t}
    (F : CarrierOfferFourierReopening c S Q η κ J v Z t) (θ : ℝ) :
    ∀ j, Tendsto (auxiliarySlot (F.auxiliary θ) j) (Bornology.cobounded Space3) (𝓝 0) ∧
      MemLp (auxiliarySlot (F.auxiliary θ) j) 6 volume ∧
      ∀ i, MemLp (partialD (auxiliarySlot (F.auxiliary θ) j) i) 2 volume :=
  fun j => ⟨reconstructedAux_graph_slot_end Q θ F.graph j,
    reconstructedAux_graph_slot_memLp_six (s := 20) (by decide) Q θ F.graph j,
    fun i => reconstructedAux_graph_slot_partialD_memLp_two (s := 20) (by decide) Q θ F.graph j i⟩

/-- The first annular prices and the developed Fourier rates upgrade
all eight auxiliary values on the original changed slice to inverse distance. -/
theorem CarrierOfferFourierReopening.auxiliary_sharp_values {c : Constants}
    {S Q η κ ξ t : ℝ} {J : ℝ≥0∞} {v : CarrierData} {Z : ℝ → Development}
    (F : CarrierOfferFourierReopening c S Q η κ J v Z t) (hJ : J < (∞ : ℝ≥0∞))
    (hv : RestartInput S ξ v) (θ : ℝ)
    (hOld : RegularOfferDensity c (fun y => offerDensityValues (Z θ) (t,y))
      (fun y => offerDensityRates c (Z θ) (t,y)) (fun y => (Z θ).2 (t,y))) :
    let a := F.auxiliary θ
    let H₀ := fun y => offerDensityValues (Z θ) (t,y)
    let D₀ := fun y => offerDensityRates c (Z θ) (t,y)
    let Hb := fun y => (H₀ y).shiftBy (restartFreeValueIncrement c v y) 1
    let Db := fun y => (D₀ y).shiftBy (restartFreeRateIncrement c v y) 1
    ∀ {R B P : ℝ}, 1 ≤ R → 0 ≤ B → 0 ≤ P →
    (∀ y : Space3, R ≤ ‖y‖ →
      ‖densityValuePerturbation (H₀ y)‖ ≤ B * ‖y‖ ^ (-1 / 2 : ℝ) ∧
      ‖densityValuePerturbation (Hb y)‖ ≤ B * ‖y‖ ^ (-1 / 2 : ℝ) ∧
      ∀ i, ‖(D₀ y).entry i‖ ≤ B * ‖y‖ ^ (-3 / 2 : ℝ) ∧
        ‖(Db y).entry i‖ ≤ B * ‖y‖ ^ (-3 / 2 : ℝ)) →
    (∀ y : Space3, R ≤ ‖y‖ → ∀ j, ‖auxiliarySlot a j y‖ ≤ P * ‖y‖ ^ (-1 / 2 : ℝ) ∧
      ∀ i, ‖partialD (auxiliarySlot a j) i y‖ ≤ P * ‖y‖ ^ (-3 / 2 : ℝ)) →
    ∃ T C : ℝ, R ≤ T ∧ 0 ≤ C ∧ ∀ (x : Space3), T ≤ ‖x‖ → ∀ j,
      ‖auxiliarySlot a j x‖ ≤ C / ‖x‖ := by
  intro a H₀ D₀ Hb Db R B P hR hB hP hBase hFirst
  let D₁ := reopenedOfferRates c v (Z θ) t a
  have hh : carrierOfferValueBudget J S η < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top hJ ENNReal.ofReal_lt_top
  have hw : carrierOfferRateBudget J S η < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top hJ ENNReal.ofReal_lt_top
  have hL2 (i : RateIndex) :
      MemLp (fun y => (D₀ y).entry i) 2 volume ∧ MemLp (fun y => (D₁ y).entry i) 2 volume := by
    have h := reopenedOffer_rate_prices (s := 20) (by decide) (by decide) hv (Z θ)
      F.graph_real hw F.values_measurable F.rates_measurable
      (fun j => (F.values_bound j).trans_lt hh) F.rates_one_bound F.rates_two_bound
      (F.values_readout θ) (F.rates_readout θ) i
    exact ⟨h.1.1,h.2.1.1⟩
  let H₁ := reopenedOfferValues c v (Z θ) t a
  let M : ℝ := ∑ i : RateIndex, ∑ k : AuxiliarySlot × Axis, ‖rateGradientEntry k i‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  let K := B + (‖slotValueMap‖ + M) * P
  have hBK : B ≤ K := le_add_of_nonneg_right (by positivity)
  have hK : 0 ≤ K := hB.trans hBK
  have hBoth (y : Space3) (hy : R ≤ ‖y‖) :
      ‖densityValuePerturbation (H₀ y)‖ ≤ K * ‖y‖ ^ (-1 / 2 : ℝ) ∧
      ‖densityValuePerturbation (H₁ y)‖ ≤ K * ‖y‖ ^ (-1 / 2 : ℝ) ∧
      ∀ i, ‖(D₀ y).entry i‖ ≤ K * ‖y‖ ^ (-3 / 2 : ℝ) ∧
        ‖(D₁ y).entry i‖ ≤ K * ‖y‖ ^ (-3 / 2 : ℝ) := by
    obtain ⟨hV₀,hVb,hD⟩ := hBase y hy
    have hy₀ := norm_nonneg y
    have hvw : 0 ≤ ‖y‖ ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hy₀ _
    have hdw : 0 ≤ ‖y‖ ^ (-3 / 2 : ℝ) := Real.rpow_nonneg hy₀ _
    refine ⟨hV₀.trans (mul_le_mul_of_nonneg_right hBK hvw),?_,fun i => ⟨
      (hD i).1.trans (mul_le_mul_of_nonneg_right hBK hdw),?_⟩⟩
    · have he : densityValuePerturbation (H₁ y) =
          densityValuePerturbation (Hb y) + slotValueMap (fun j => auxiliarySlot a j y) :=
        densityValuePerturbation_shiftJet (Hb y) a y
      rw [he]
      refine (norm_add_le _ _).trans ((add_le_add hVb
        (slotValueMap_norm_le_of_bounds _ (mul_nonneg hP hvw) _ (fun j => (hFirst y hy j).1))).trans ?_)
      calc
        _ = (B + ‖slotValueMap‖ * P) * ‖y‖ ^ (-1 / 2 : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [K]; nlinarith [mul_nonneg hM hP]) hvw
    · have he : (D₁ y).entry i = (Db y).entry i +
          ∑ k : AuxiliarySlot × Axis,
            partialD (auxiliarySlot a k.1) k.2 y * rateGradientEntry k i := by
        simp only [D₁, reopenedOfferRates, Db, D₀, DensityRates.entry_shiftBy, one_mul,
          jetRateEntry_expand, auxiliaryJetAt, auxiliaryJet]
      have hsum : ∑ k : AuxiliarySlot × Axis, ‖rateGradientEntry k i‖ ≤ M :=
        Finset.single_le_sum (f := fun i => ∑ k : AuxiliarySlot × Axis, ‖rateGradientEntry k i‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      have hAux :
          ‖∑ k : AuxiliarySlot × Axis,
            partialD (auxiliarySlot a k.1) k.2 y * rateGradientEntry k i‖ ≤
            (P * ‖y‖ ^ (-3 / 2 : ℝ)) * M := by
        refine (norm_sum_le _ _).trans ?_
        simp only [norm_mul]
        exact (Finset.sum_le_sum (g := fun k =>
          (P * ‖y‖ ^ (-3 / 2 : ℝ)) * ‖rateGradientEntry k i‖)
          (fun k _ => mul_le_mul_of_nonneg_right ((hFirst y hy k.1).2 k.2) (norm_nonneg _))).trans
          (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum (mul_nonneg hP hdw))
      rw [he]
      refine (norm_add_le _ _).trans ((add_le_add (hD i).2 hAux).trans ?_)
      calc
        _ = (B + M * P) * ‖y‖ ^ (-3 / 2 : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by
          dsimp [K]
          nlinarith [
          mul_nonneg (norm_nonneg slotValueMap) hP]) hdw
  obtain ⟨T,C,hT,hC,hSources⟩ := reopenedOffer_newtonSourceEnds hv F.auxiliary_regular F.residual
    θ hOld hR hK hL2 hBoth
  have hT₁ := hR.trans hT
  obtain ⟨D,hD,hSharp⟩ := reopenedOffer_sharpValueDecay hv F.auxiliary_regular F.residual θ hOld
    hT₁ hP hC (fun j => (F.auxiliary_spatial_energy θ j).1)
    (fun y hy => hFirst y (hT.trans hy)) (fun j => (hSources j).1)
    (fun y hy j i => (hSources j).2 y hy i)
  exact ⟨2 * T,D,by linarith,hD,hSharp⟩

end QG.Scalar.Geometry.AuxiliaryPrice
