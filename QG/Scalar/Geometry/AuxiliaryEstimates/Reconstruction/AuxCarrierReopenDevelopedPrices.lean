import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierGlobalOfferReopen
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferMetricPrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferRatePrices

/-! Physical Lebesgue and pointwise budgets of the reopened charge inputs. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 4000
set_option maxHeartbeats 2500000

open private tendsto_weakScale_power
  from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

/-- Unit-lapse metric and physical rates before and after the actual
compact reopening. The physical measure is spatial Lebesgue and the
metric estimate is pointwise on the entire slice. -/
def CarrierOfferChargePrices (c : Constants) (X C : ℝ) (v : CarrierData)
    (Z : Development) (t : ℝ) (a : Aux) : Prop :=
  let u := fun x => (noShiftValues (offerDensityValues Z (t,x)) 0).coords
  let u' := fun x => (noShiftValues (reopenedOfferValues c v Z t a x) 0).coords
  let d := fun i x => (noShiftRates (offerDensityRates c Z (t,x)) 0).entry i
  let d' := fun i x => (noShiftRates (reopenedOfferRates c v Z t a x) 0).entry i
  (∀ x, ‖u x - flatBulkCoords‖ ≤ C * X ^ 2 ∧
    ‖u' x - flatBulkCoords‖ ≤ C * X ^ 2 ∧ ‖u' x - u x‖ ≤ C * X ^ 2) ∧
  (∀ i, (MemLp (d i) 2 volume ∧ lpNorm (d i) 2 volume ≤ C * X) ∧
    (MemLp (d' i) 2 volume ∧ lpNorm (d' i) 2 volume ≤ C * X) ∧
    lpNorm (d' i - d i) 2 volume ≤ C * X ^ 2)

/-- Projecting out the lapse and shift rates preserves all Lebesgue
prices for a pair and its increment. -/
private theorem noShiftRates_price {C X : ℝ} (hC : 0 ≤ C) (hX : 0 ≤ X)
    (D E : Space3 → DensityRates) (i : RateIndex)
    (h : ∀ j, let d := fun x => (D x).entry j
      let e := fun x => (E x).entry j
      (MemLp d 2 volume ∧ lpNorm d 2 volume ≤ C * X) ∧
      (MemLp e 2 volume ∧ lpNorm e 2 volume ≤ C * X) ∧
      lpNorm (e - d) 2 volume ≤ C * X ^ 2) :
    let d := fun x => (noShiftRates (D x) 0).entry i
    let e := fun x => (noShiftRates (E x) 0).entry i
    (MemLp d 2 volume ∧ lpNorm d 2 volume ≤ C * X) ∧
    (MemLp e 2 volume ∧ lpNorm e 2 volume ≤ C * X) ∧
    lpNorm (e - d) 2 volume ≤ C * X ^ 2 := by
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
  · exact h (.inl (k,i,j))
  · exact h (.inr (.inl (i,j)))
  · exact h (.inr (.inr (.inl ())))
  · exact h (.inr (.inr (.inr (.inl i))))
  all_goals
    change (MemLp (0 : Space3 → ℝ) 2 volume ∧ lpNorm (0 : Space3 → ℝ) 2 volume ≤ C * X) ∧
      (MemLp (0 : Space3 → ℝ) 2 volume ∧ lpNorm (0 : Space3 → ℝ) 2 volume ≤ C * X) ∧
      lpNorm ((0 : Space3 → ℝ) - 0) 2 volume ≤ C * X ^ 2
    simp [mul_nonneg hC hX, mul_nonneg hC (sq_nonneg X)]

/-- The uniform physical charge inputs follow from the actual Fourier
graph and its cubic radius. The comparison price of the increments uses
only the zero-mode addition and its auxiliary correction. -/
theorem eventually_carrierOffer_chargePrices (c : Constants) {J : ℝ≥0∞} (hJ : J < ∞)
    {η ξ α κ : ℝ} (hη : η ≤ α) (hξ : ξ ≤ α) (hα : 0 ≤ α)
    (hα' : α < 1/2) (hκ : κ < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ S : ℝ in atTop,
      ∀ Q (v : CarrierData) (Z : ℝ → Development) t,
      RestartInput S ξ v →
      ∀ F : CarrierOfferFourierReopening c S Q η κ J v Z t, ∀ θ,
        CarrierOfferChargePrices c (S ^ α * weakScale S) C v (Z θ) t (F.auxiliary θ) := by
  let N := ‖(auxFourierNormalization : ℂ)‖ₑ
  let D := freeCarrierConstant c
  let U := affineValueConstant
  let V := affineRateConstant
  let C := N.toReal * (J.toReal + D.toReal + U.toReal) + (J.toReal + D.toReal + V.toReal)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : D < ∞ := freeCarrierConstant_lt_top c
  have hU : U < ∞ := affineValueConstant_lt_top
  have hV : V < ∞ := affineRateConstant_lt_top
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_weakScale_power hα').eventually_le_const zero_lt_one,
    (tendsto_weakScale_power hκ).eventually_le_const zero_lt_one] with S hS hX hSmall
  intro Q v Z t hv F θ
  let X := S ^ α * weakScale S
  let h := carrierOfferValueBudget J S η
  let w := carrierOfferRateBudget J S η
  let b := carrierRestartBudget c S ξ
  have hS₀ : 0 ≤ S := by linarith
  have hμ := weakScale_nonneg hS
  have hSα := Real.one_le_rpow hS hα
  have hX₀ : 0 ≤ X := mul_nonneg (Real.rpow_nonneg hS₀ _) hμ
  have hQuad (e : ℝ) (he : e ≤ α) : S ^ e * weakScale S ^ 2 ≤ X ^ 2 := by
    rw [show X ^ 2 = (S ^ α) ^ 2 * weakScale S ^ 2 from mul_pow _ _ _]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hS he).trans
      (by nlinarith [sq_nonneg (S ^ α - 1)])) (sq_nonneg _)
  have hz : ‖F.graph‖ ≤ X ^ 2 := F.graph_bound.trans <| by
    calc
      carrierReopenRadius S κ = weakScale S ^ 2 * (S ^ κ * weakScale S) / 14 := by
        unfold carrierReopenRadius
        ring
      _ ≤ weakScale S ^ 2 := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 14)]
        have h := mul_le_mul_of_nonneg_left hSmall (sq_nonneg (weakScale S))
        linarith [sq_nonneg (weakScale S)]
      _ ≤ X ^ 2 := by simpa using hQuad 0 (by linarith)
  have hh : h < ∞ := ENNReal.mul_lt_top hJ ENNReal.ofReal_lt_top
  have hw : w < ∞ := ENNReal.mul_lt_top hJ ENNReal.ofReal_lt_top
  have hb : b < ∞ := ENNReal.mul_lt_top hD ENNReal.ofReal_lt_top
  have hValue : h.toReal ≤ J.toReal * X ^ 2 := by
    change (J * ENNReal.ofReal (S ^ η * weakScale S ^ 2)).toReal ≤ _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    exact mul_le_mul_of_nonneg_left (hQuad η hη) ENNReal.toReal_nonneg
  have hRate : w.toReal ≤ J.toReal * X := by
    change (J * ENNReal.ofReal (S ^ η * weakScale S)).toReal ≤ _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hS hη) hμ) ENNReal.toReal_nonneg
  have hFree : b.toReal ≤ D.toReal * X ^ 2 := by
    change (D * ENNReal.ofReal (weakScale S ^ 2 * S ^ ξ)).toReal ≤ _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm (weakScale S ^ 2)]
    exact mul_le_mul_of_nonneg_left (hQuad ξ hξ) ENNReal.toReal_nonneg
  have hIncrement {A : ℝ≥0∞} (hA : A < ∞) :
      (b + A * ‖F.graph‖ₑ).toReal ≤ (D.toReal + A.toReal) * X ^ 2 := by
    rw [ENNReal.toReal_add hb.ne (ENNReal.mul_lt_top hA enorm_lt_top).ne,
      ENNReal.toReal_mul, toReal_enorm, add_mul]
    exact add_le_add hFree (mul_le_mul_of_nonneg_left hz ENNReal.toReal_nonneg)
  have hCombined {A : ℝ≥0∞} (hA : A < ∞) :
      (w + (b + A * ‖F.graph‖ₑ)).toReal ≤ (J.toReal + D.toReal + A.toReal) * X := by
    rw [ENNReal.toReal_add hw.ne (ENNReal.add_lt_top.mpr ⟨hb, ENNReal.mul_lt_top hA enorm_lt_top⟩).ne,
      add_assoc J.toReal, add_mul]
    apply add_le_add hRate ((hIncrement hA).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (show X ≤ 1 from hX) hX₀]
  have hC₁ : N.toReal * (J.toReal + D.toReal + U.toReal) ≤ C :=
    le_add_of_nonneg_right (by positivity)
  have hC₂ : J.toReal + D.toReal + V.toReal ≤ C :=
    le_add_of_nonneg_left (by positivity)
  have hV₁ : J.toReal ≤ J.toReal + D.toReal + V.toReal :=
    (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  have hV₂ : D.toReal + V.toReal ≤ J.toReal + D.toReal + V.toReal := by
    rw [add_assoc]
    exact le_add_of_nonneg_left ENNReal.toReal_nonneg
  refine ⟨fun x => ?_,fun i => ?_⟩
  · obtain ⟨hOld,hNew,hCh⟩ := reopenedOffer_metric_prices (θ := θ) (by decide) (by decide)
      hv (Z θ) F.graph_real hh F.values_measurable F.rates_measurable F.values_bound
      (fun i => (F.rates_one_bound i).trans_lt hw) (F.values_readout θ) (F.rates_readout θ) x
    have hOld' : (N * h).toReal ≤ C * X ^ 2 := by
      rw [ENNReal.toReal_mul]
      refine (mul_le_mul_of_nonneg_left hValue ENNReal.toReal_nonneg).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ENNReal.toReal_nonneg |>.trans
          (le_add_of_nonneg_right ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg).trans hC₁)
        (sq_nonneg _)
    have hInc : b + U * ‖F.graph‖ₑ < ∞ := ENNReal.add_lt_top.mpr ⟨hb, ENNReal.mul_lt_top hU enorm_lt_top⟩
    have hNew' : (N * (h + (b + U * ‖F.graph‖ₑ))).toReal ≤ C * X ^ 2 := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_add hh.ne hInc.ne]
      refine (mul_le_mul_of_nonneg_left (add_le_add hValue (hIncrement hU)) ENNReal.toReal_nonneg).trans ?_
      rw [← add_mul, ← mul_assoc, ← add_assoc J.toReal]
      exact mul_le_mul_of_nonneg_right hC₁ (sq_nonneg _)
    have hCh' : (N * (b + U * ‖F.graph‖ₑ)).toReal ≤ C * X ^ 2 := by
      apply le_trans (ENNReal.toReal_mono (ENNReal.mul_lt_top enorm_lt_top
        (ENNReal.add_lt_top.mpr ⟨hh,hInc⟩)).ne
          (mul_le_mul_right (le_add_of_nonneg_left bot_le) N)) hNew'
    exact ⟨hOld.trans hOld',hNew.trans hNew',hCh.trans hCh'⟩
  · refine noShiftRates_price hC hX₀ _ _ i fun j => ?_
    obtain ⟨hOld,hNew,hCh⟩ := reopenedOffer_rate_prices (θ := θ) (by decide) (by decide)
      hv (Z θ) F.graph_real hw F.values_measurable F.rates_measurable
      (fun i => (F.values_bound i).trans_lt hh) F.rates_one_bound F.rates_two_bound
      (F.values_readout θ) (F.rates_readout θ) j
    exact ⟨⟨hOld.1,hOld.2.trans (hRate.trans
      (mul_le_mul_of_nonneg_right (hV₁.trans hC₂) hX₀))⟩,
      ⟨hNew.1,hNew.2.trans ((hCombined hV).trans (mul_le_mul_of_nonneg_right hC₂ hX₀))⟩,
      hCh.2.trans ((hIncrement hV).trans (mul_le_mul_of_nonneg_right (hV₂.trans hC₂) (sq_nonneg _)))⟩

end QG.Scalar.Geometry.AuxiliaryPrice
