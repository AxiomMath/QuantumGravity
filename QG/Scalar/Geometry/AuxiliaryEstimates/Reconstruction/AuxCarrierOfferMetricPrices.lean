import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferWeakReopen
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenMassPrice

/-! The actual spatial coefficient and its change in the reopened mass. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private valueCorrection valueCorrection_norm_le
  from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxAffineCarrier
open private evalMode_sub_of_norm
  from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferWeakReopen

/-- The uniform spatial metric margins in the mass estimate use the same
developed Fourier values and the same auxiliary graph as the residual. -/
theorem reopenedOffer_metric_prices {s : ℕ} (hs : 1 ≤ s) (hs25 : s ≤ 25)
    {c : Constants} {S Q ξ t θ : ℝ} {v : CarrierData} (hv : RestartInput S ξ v)
    (Z : Development) {z : AuxiliaryModeGraph Q} (hz : z ∈ RealAuxiliaryModeGraph s Q)
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity} {h : ℝ≥0∞} (hh : h < ∞)
    (hH : ∀ i l, Measurable (H i l)) (hW : ∀ i l, Measurable (W i l))
    (hH₁ : ∀ i, modeSourceNorm s 1 (H i) ≤ h) (hW₁ : ∀ i, modeSourceNorm s 1 (W i) < ∞)
    (hReadV : ∀ x i, evalMode Q (H i) θ x = (densityValueOffset (offerDensityValues Z (t,x)) i : ℂ))
    (hReadW : ∀ x i, evalMode Q (W i) θ x = ((offerDensityRates c Z (t,x)).entry i : ℂ))
    (x : Space3) :
    let a := reconstructedAux Q (fun j => graphDensity s (z j)) θ
    let old := (noShiftValues (offerDensityValues Z (t,x)) 0).coords
    let changed := (noShiftValues (reopenedOfferValues c v Z t a x) 0).coords
    let C := ‖(auxFourierNormalization : ℂ)‖ₑ
    let Δ := freeCarrierConstant c * ENNReal.ofReal (weakScale S ^ 2 * S ^ ξ) +
      affineValueConstant * ‖z‖ₑ
    ‖old - flatBulkCoords‖ ≤ (C*h).toReal ∧
    ‖changed - flatBulkCoords‖ ≤ (C*(h+Δ)).toReal ∧
    ‖changed - old‖ ≤ (C*Δ).toReal := by
  intro a old changed C Δ
  let b := freeCarrierConstant c * ENNReal.ofReal (weakScale S ^ 2 * S ^ ξ)
  let A (i : ValueIndex) := affineCarrierValues s (changedCarrierValues c v H) z i
  let D (i : ValueIndex) := (carrierFreeValues c v i) + valueCorrection s z i
  have hD (i) : A i - H i = D i := by
    unfold A D affineCarrierValues changedCarrierValues
    abel
  have hFree := (RestartInput_freeBudgets hs25 c hv).1
  have hb : b < ∞ := ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top
  have hΔ : Δ < ∞ := ENNReal.add_lt_top.mpr ⟨hb,
    ENNReal.mul_lt_top affineValueConstant_lt_top enorm_lt_top⟩
  have hTotal := ENNReal.add_lt_top.mpr ⟨hh,hΔ⟩
  have hA (i l) : Measurable (A i l) :=
    affineCarrierValues_measurable (fun k l => (hH k l).add (carrierFreeValues_measurable c v k l)) z i l
  have hDMeas (i l) : Measurable (D i l) := by rw [← hD]; exact (hA i l).sub (hH i l)
  have hNormD (i) : modeSourceNorm s 1 (D i) ≤ Δ :=
    (modeSourceNorm_add_le s le_rfl _ _).trans (add_le_add (hFree i) (valueCorrection_norm_le z i))
  have hNormA (i) : modeSourceNorm s 1 (A i) ≤ h + Δ := by
    have he : A i = H i + D i := by rw [← hD]; abel
    rw [he]
    exact (modeSourceNorm_add_le s le_rfl _ _).trans (add_le_add (hH₁ i) (hNormD i))
  have hReadA (i) : evalMode Q (A i) θ x =
      (densityValueOffset (reopenedOfferValues c v Z t a x) i : ℂ) :=
    (evalMode_changedCarrier_physical hs c hv H W hH hW (fun k => (hH₁ k).trans_lt hh)
      hW₁ hz θ x _ _ (hReadV x) (hReadW x)).1 i
  have hReadD (i) : evalMode Q (D i) θ x =
      ((densityValueOffset (reopenedOfferValues c v Z t a x) i -
        densityValueOffset (offerDensityValues Z (t,x)) i : ℝ) : ℂ) := by
    rw [← hD, evalMode_sub_of_norm x (hA i) (hH i) ((hNormA i).trans_lt hTotal)
      ((hH₁ i).trans_lt hh), hReadA, hReadV, Complex.ofReal_sub]
  have hPrice {f : ModeDensity} {B : ℝ≥0∞} (hB : B < ∞) (hm : ∀ l, Measurable (f l))
      (hf : modeSourceNorm s 1 f ≤ B) {d : ℝ} (hd : evalMode Q f θ x = (d : ℂ)) :
      ‖d‖ ≤ (C*B).toReal := by
    have h := (evalMode_enorm_le (s := s) Q θ x (fun l => (hm l).aestronglyMeasurable)).trans
      (mul_le_mul_right hf C)
    have h' := ENNReal.toReal_mono (ENNReal.mul_lt_top enorm_lt_top hB).ne h
    simpa only [hd, toReal_enorm, Complex.norm_real] using h'
  have hEntry {U V : DensityValues} {B : ℝ} (hB : 0 ≤ B)
      (hb : ∀ i j, ‖U.metric i j - V.metric i j‖ ≤ B) :
      ‖(noShiftValues U 0).coords - (noShiftValues V 0).coords‖ ≤ B := by
    simp only [noShiftValues, DensityValues.coords, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
      sub_self, norm_zero]
    exact max_le ((pi_norm_le_iff_of_nonneg hB).mpr fun i =>
      (pi_norm_le_iff_of_nonneg hB).mpr fun j => hb i j) hB
  have hflat (V : DensityValues) (i j : Axis) :
      densityValueOffset V (.inl (i,j)) = V.metric i j - kr i j := rfl
  let I : DensityValues := ⟨1,0,0⟩
  have hI : (noShiftValues I 0).coords = flatBulkCoords := rfl
  refine ⟨?_,?_,?_⟩
  · rw [← hI]
    apply hEntry ENNReal.toReal_nonneg
    intro i j
    change ‖(offerDensityValues Z (t,x)).metric i j - kr i j‖ ≤ _
    exact hPrice hh (hH _) (hH₁ _) (hReadV x (.inl (i,j)))
  · rw [← hI]
    apply hEntry ENNReal.toReal_nonneg
    intro i j
    change ‖(reopenedOfferValues c v Z t a x).metric i j - kr i j‖ ≤ _
    exact hPrice hTotal (hA _) (hNormA _) (hReadA (.inl (i,j)))
  · apply hEntry ENNReal.toReal_nonneg
    intro i j
    have he : (reopenedOfferValues c v Z t a x).metric i j - (offerDensityValues Z (t,x)).metric i j =
        densityValueOffset (reopenedOfferValues c v Z t a x) (.inl (i,j)) -
        densityValueOffset (offerDensityValues Z (t,x)) (.inl (i,j)) := by rw [hflat, hflat]; ring
    rw [he]
    exact hPrice hΔ (hDMeas _) (hNormD _) (hReadD (.inl (i,j)))

end QG.Scalar.Geometry.AuxiliaryPrice
