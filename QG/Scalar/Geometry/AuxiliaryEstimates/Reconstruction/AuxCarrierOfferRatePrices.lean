import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferWeakReopen
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntrancePrices

/-! Physical rate prices for the actual developed offer and its increment. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private rateCorrection rateCorrection_norm_le
  from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxAffineCarrier
open private evalMode_sub_of_norm
  from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferWeakReopen

private theorem realRate_of_evalMode {s : ℕ} {Q θ : ℝ} {W : ModeDensity}
    {p : Space3 → ℝ} {B : ℝ≥0∞} (hB : B < ∞)
    (hMeas : ∀ l, Measurable (W l)) (h₁ : modeSourceNorm s 1 W < ∞)
    (h₂ : modeSourceNorm s 2 W ≤ B)
    (hRead : ∀ x, evalMode Q W θ x = (p x : ℂ)) :
    MemLp p 2 volume ∧ lpNorm p 2 volume ≤ B.toReal := by
  have hf := evalMode_memLp_two Q θ hMeas h₁ (h₂.trans_lt hB)
  have he : Complex.re ∘ evalMode Q W θ = p := funext fun x => congrArg Complex.re (hRead x)
  have hp := evalMode_re_memLp_two hf
  rw [he] at hp
  refine ⟨hp,?_⟩
  rw [← toReal_eLpNorm]
  apply ENNReal.toReal_mono hB.ne
  have hN : eLpNorm p 2 volume = eLpNorm (evalMode Q W θ) 2 volume :=
    eLpNorm_congr_norm_ae hp.aestronglyMeasurable hf.aestronglyMeasurable
      (.of_forall fun x => by rw [hRead, Complex.norm_real])
  rw [hN]
  exact (evalMode_eLpNorm_le Q θ hMeas h₁ (h₂.trans_lt hB)).trans h₂

/-- Transfer the developed periodic rates to physical spatial Lebesgue
measure. The price of the increment includes only the restart datum and
its solved auxiliary correction. -/
theorem reopenedOffer_rate_prices {s : ℕ} (hs : 1 ≤ s) (hs25 : s ≤ 25)
    {c : Constants} {S Q ξ t θ : ℝ} {v : CarrierData} (hv : RestartInput S ξ v)
    (Z : Development) {z : AuxiliaryModeGraph Q} (hz : z ∈ RealAuxiliaryModeGraph s Q)
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity} {w : ℝ≥0∞} (hw : w < ∞)
    (hH : ∀ i l, Measurable (H i l)) (hW : ∀ i l, Measurable (W i l))
    (hH₁ : ∀ i, modeSourceNorm s 1 (H i) < ∞)
    (hW₁ : ∀ i, modeSourceNorm s 1 (W i) ≤ w) (hW₂ : ∀ i, modeSourceNorm s 2 (W i) ≤ w)
    (hReadV : ∀ x i, evalMode Q (H i) θ x = (densityValueOffset (offerDensityValues Z (t,x)) i : ℂ))
    (hReadW : ∀ x i, evalMode Q (W i) θ x = ((offerDensityRates c Z (t,x)).entry i : ℂ))
    (i : RateIndex) :
    let a := reconstructedAux Q (fun j => graphDensity s (z j)) θ
    let old := fun x => (offerDensityRates c Z (t,x)).entry i
    let changed := fun x => (reopenedOfferRates c v Z t a x).entry i
    let Δ := freeCarrierConstant c * ENNReal.ofReal (weakScale S ^ 2 * S ^ ξ) +
      affineRateConstant * ‖z‖ₑ
    (MemLp old 2 volume ∧ lpNorm old 2 volume ≤ w.toReal) ∧
    (MemLp changed 2 volume ∧ lpNorm changed 2 volume ≤ (w + Δ).toReal) ∧
    (MemLp (changed - old) 2 volume ∧ lpNorm (changed - old) 2 volume ≤ Δ.toReal) := by
  intro a old changed Δ
  let b := freeCarrierConstant c * ENNReal.ofReal (weakScale S ^ 2 * S ^ ξ)
  let U := changedCarrierRates c v W
  let A := affineCarrierRates s U z i
  let D := (carrierFreeRates c 0 v i) + rateCorrection s z i
  have hD : A - W i = D := by
    unfold A U D affineCarrierRates changedCarrierRates
    abel
  have hFree := RestartInput_freeBudgets hs25 c hv
  have hb : b < ∞ := ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top
  have hΔ : Δ < ∞ := ENNReal.add_lt_top.mpr ⟨hb,
    ENNReal.mul_lt_top affineRateConstant_lt_top enorm_lt_top⟩
  have hTotal := ENNReal.add_lt_top.mpr ⟨hw,hΔ⟩
  have hBudget {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) :
      modeSourceNorm s p (W i) ≤ w ∧ modeSourceNorm s p (carrierFreeRates c 0 v i) ≤ b := by
    rcases hp with rfl | rfl
    · exact ⟨hW₁ i,hFree.2.1 i⟩
    · exact ⟨hW₂ i,hFree.2.2 i⟩
  have hU (k l) : Measurable (U k l) := (hW k l).add (carrierFreeRates_measurable c 0 v k l)
  have hA : ∀ l, Measurable (A l) := affineCarrierRates_measurable hU z i
  have hDMeas (l) : Measurable (D l) := by
    rw [← hD]
    exact (hA l).sub (hW i l)
  have hNormD {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) : modeSourceNorm s p D ≤ Δ := by
    have h₁ : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
    exact (modeSourceNorm_add_le s h₁ _ _).trans
      (add_le_add (hBudget hp).2 (rateCorrection_norm_le z i hp))
  have hNormA {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) : modeSourceNorm s p A ≤ w + Δ := by
    have h₁ : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
    have he : A = W i + D := by rw [← hD]; abel
    rw [he]
    exact (modeSourceNorm_add_le s h₁ _ _).trans (add_le_add (hBudget hp).1 (hNormD hp))
  have hReadA (x : Space3) : evalMode Q A θ x = (changed x : ℂ) :=
    (evalMode_changedCarrier_physical hs c hv H W hH hW hH₁
      (fun k => (hW₁ k).trans_lt hw) hz θ x _ _ (hReadV x) (hReadW x)).2 i
  have hReadD (x : Space3) : evalMode Q D θ x = ((changed - old) x : ℂ) := by
    rw [← hD, evalMode_sub_of_norm x hA (hW i) ((hNormA (Or.inl rfl)).trans_lt hTotal)
      ((hW₁ i).trans_lt hw), hReadA, hReadW]
    exact (Complex.ofReal_sub _ _).symm
  exact ⟨realRate_of_evalMode hw (hW i) ((hW₁ i).trans_lt hw) (hW₂ i) (fun x => hReadW x i),
    realRate_of_evalMode hTotal hA ((hNormA (Or.inl rfl)).trans_lt hTotal) (hNormA (Or.inr rfl)) hReadA,
    realRate_of_evalMode hΔ hDMeas ((hNormD (Or.inl rfl)).trans_lt hΔ) (hNormD (Or.inr rfl)) hReadD⟩

end QG.Scalar.Geometry.AuxiliaryPrice
