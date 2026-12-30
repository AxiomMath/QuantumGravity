import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualModes
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFluxWitness

/-! Source budgets for the full finite periodic value and flux loads. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian

def normalizedProductConstant (s : ℕ) : ℝ≥0∞ :=
  ‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((2 : ℝ) ^ s)

def ModeYoungBound (s : ℕ) (p q r : ℝ≥0∞) : Prop :=
  ∀ {f g : ModeDensity}, (∀ l, Measurable (f l)) → (∀ l, Measurable (g l)) →
    modeSourceNorm s r (normalizedModeProduct f g) ≤ normalizedProductConstant s *
      (modeSourceNorm s p f * modeSourceNorm s q g)

private theorem normalizedModeProduct_bound {s : ℕ} {p q r : ℝ≥0∞}
    (h : ∀ {f g : ModeDensity}, (∀ l, Measurable (f l)) → (∀ l, Measurable (g l)) →
      modeSourceNorm s r (modeProduct f g) ≤ ENNReal.ofReal ((2 : ℝ) ^ s) *
        (modeSourceNorm s p f * modeSourceNorm s q g)) : ModeYoungBound s p q r := by
  intro f g hf hg
  unfold normalizedModeProduct normalizedProductConstant
  rw [modeSourceNorm_const_mul, mul_assoc]
  exact mul_le_mul_right (h hf hg) _

theorem normalizedModeYoung_L1 (s : ℕ) : ModeYoungBound s 1 1 1 :=
  normalizedModeProduct_bound modeProduct_L1

theorem normalizedModeYoung_L2 (s : ℕ) : ModeYoungBound s 1 2 2 :=
  normalizedModeProduct_bound modeProduct_L2

theorem normalizedModeYoung_Linfty (s : ℕ) : ModeYoungBound s 2 2 ∞ :=
  normalizedModeProduct_bound modeProduct_Linfty

theorem normalizedModeYoung_L1_Linfty (s : ℕ) : ModeYoungBound s 1 ∞ ∞ :=
  normalizedModeProduct_bound modeProduct_L1_Linfty

theorem normalizedModeProduct_sub_bound {s : ℕ} {p q r : ℝ≥0∞} (hr : 1 ≤ r)
    (hYoung : ModeYoungBound s p q r) {f g f' g' : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l))
    (hf' : ∀ l, Measurable (f' l)) (hg' : ∀ l, Measurable (g' l))
    (hF : modeSourceNorm s 1 f < ∞) (hG : modeSourceNorm s 1 g < ∞)
    (hF' : modeSourceNorm s 1 f' < ∞) (hG' : modeSourceNorm s 1 g' < ∞) :
    modeSourceNorm s r (normalizedModeProduct f g - normalizedModeProduct f' g') ≤
      normalizedProductConstant s *
        (modeSourceNorm s p f * modeSourceNorm s q (g - g') +
           modeSourceNorm s p (f - f') * modeSourceNorm s q g') := by
  obtain ⟨hfi, hfs⟩ := modeSourceNorm_L1_integrable (fun l => (hf l).aestronglyMeasurable) hF
  obtain ⟨hgi, hgs⟩ := modeSourceNorm_L1_integrable (fun l => (hg l).aestronglyMeasurable) hG
  obtain ⟨hfi', hfs'⟩ := modeSourceNorm_L1_integrable (fun l => (hf' l).aestronglyMeasurable) hF'
  obtain ⟨hgi', hgs'⟩ := modeSourceNorm_L1_integrable (fun l => (hg' l).aestronglyMeasurable) hG'
  have he (l : ℤ) : (normalizedModeProduct f g - normalizedModeProduct f' g') l =ᵐ[volume]
      (normalizedModeProduct f (g - g') + normalizedModeProduct (f - f') g') l := by
    filter_upwards [modeProduct_sub_right_ae hfi hgi hgi' hfs hgs hgs' l,
      modeProduct_sub_left_ae hfi hfi' hgi' hfs hfs' hgs' l] with k h₁ h₂
    simp only [normalizedModeProduct, Pi.sub_apply, Pi.add_apply]
    rw [show modeProduct f (g - g') l k = _ from h₁, show modeProduct (f - f') g' l k = _ from h₂]
    ring
  rw [modeSourceNorm_congr_ae he, mul_add]
  exact (modeSourceNorm_add_le s hr _ _).trans (add_le_add
    (hYoung hf (fun l => (hg l).sub (hg' l))) (hYoung (fun l => (hf l).sub (hf' l)) hg'))

theorem rateValueModes_bound {s : ℕ} {p q r : ℝ≥0∞} (hr : 1 ≤ r)
    (hInner : ModeYoungBound s p q r) (hOuter : ModeYoungBound s 1 r r)
    (c : Constants) (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity} (j : AuxiliarySlot) {b u v : ℝ≥0∞}
    (hH : ∀ i l, Measurable (H i l)) (hW : ∀ i l, Measurable (W i l))
    (hC : ∀ i k, modeSourceNorm s 1 (modeTaylorSeries (a (.inr (j, i, k))) H) ≤ b)
    (hp : ∀ i, modeSourceNorm s p (W i) ≤ u) (hq : ∀ i, modeSourceNorm s q (W i) ≤ v) :
    modeSourceNorm s r (rateValueModes c a H W j) ≤
      ∑ i : RateIndex, ∑ k : RateIndex,
        (‖(rateEntryVariation c flatValues j i k : ℂ)‖ₑ + normalizedProductConstant s * b) *
          (normalizedProductConstant s * (u * v)) := by
  let rates i k := normalizedModeProduct (W i) (W k)
  let coeff i k := modeTaylorSeries (a (.inr (j, i, k))) H
  let L i k : ModeDensity := fun l x => (rateEntryVariation c flatValues j i k : ℂ) * rates i k l x
  let R i k := normalizedModeProduct (coeff i k) (rates i k)
  change modeSourceNorm s r (∑ i, ∑ k, (L i k + R i k)) ≤ _
  refine (modeSourceNorm_sum_le _ s hr _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (modeSourceNorm_sum_le _ s hr _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hRates : modeSourceNorm s r (rates i k) ≤ normalizedProductConstant s * (u * v) :=
    (hInner (hW i) (hW k)).trans (mul_le_mul_right (mul_le_mul' (hp i) (hq k)) _)
  have hL : modeSourceNorm s r (L i k) ≤
      ‖(rateEntryVariation c flatValues j i k : ℂ)‖ₑ * (normalizedProductConstant s * (u * v)) := by
    dsimp only [L]
    rw [modeSourceNorm_const_mul]
    exact mul_le_mul_right hRates _
  have hR := (hOuter (modeTaylorSeries_measurable (a (.inr (j, i, k))) hH)
    (normalizedModeProduct_measurable (hW i) (hW k))).trans
      (mul_le_mul_right (mul_le_mul' (hC i k) hRates) (normalizedProductConstant s))
  refine (modeSourceNorm_add_le s hr (L i k) (R i k)).trans ((add_le_add hL hR).trans_eq ?_)
  rw [add_mul, mul_assoc (normalizedProductConstant s) b]

set_option maxHeartbeats 1000000 in
theorem rateValueModes_sub_bound {s : ℕ} {p q r : ℝ≥0∞} (hr : 1 ≤ r)
    (hInner : ModeYoungBound s p q r) (hOuter : ModeYoungBound s 1 r r)
    (c : Constants) (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    {H H' : ValueIndex → ModeDensity} {W W' : RateIndex → ModeDensity} (j : AuxiliarySlot)
    {b db u v du dv : ℝ≥0∞} (hH : ∀ i l, Measurable (H i l)) (hH' : ∀ i l, Measurable (H' i l))
    (hW : ∀ i l, Measurable (W i l)) (hW' : ∀ i l, Measurable (W' i l))
    (hCfin : ∀ i k, modeSourceNorm s 1 (modeTaylorSeries (a (.inr (j, i, k))) H) < ∞)
    (hCfin' : ∀ i k, modeSourceNorm s 1 (modeTaylorSeries (a (.inr (j, i, k))) H') < ∞)
    (hWfin : ∀ i, modeSourceNorm s 1 (W i) < ∞) (hWfin' : ∀ i, modeSourceNorm s 1 (W' i) < ∞)
    (hC : ∀ i k, modeSourceNorm s 1 (modeTaylorSeries (a (.inr (j, i, k))) H) ≤ b)
    (hdC : ∀ i k, modeSourceNorm s 1
      (modeTaylorSeries (a (.inr (j, i, k))) H - modeTaylorSeries (a (.inr (j, i, k))) H') ≤ db)
    (hp : ∀ i, modeSourceNorm s p (W i) ≤ u) (hp' : ∀ i, modeSourceNorm s p (W' i) ≤ u)
    (hq' : ∀ i, modeSourceNorm s q (W' i) ≤ v)
    (hdp : ∀ i, modeSourceNorm s p (W i - W' i) ≤ du) (hdq : ∀ i, modeSourceNorm s q (W i - W' i) ≤ dv) :
    modeSourceNorm s r (rateValueModes c a H W j - rateValueModes c a H' W' j) ≤
      ∑ i : RateIndex, ∑ k : RateIndex,
        ((‖(rateEntryVariation c flatValues j i k : ℂ)‖ₑ + normalizedProductConstant s * b) *
          (normalizedProductConstant s * (u * dv + du * v)) +
        normalizedProductConstant s * db * (normalizedProductConstant s * (u * v))) := by
  let rates (V : RateIndex → ModeDensity) i k := normalizedModeProduct (V i) (V k)
  let C (F : ValueIndex → ModeDensity) i k := modeTaylorSeries (a (.inr (j, i, k))) F
  let L (V : RateIndex → ModeDensity) i k : ModeDensity := fun l x =>
    (rateEntryVariation c flatValues j i k : ℂ) * rates V i k l x
  let R (F : ValueIndex → ModeDensity) (V : RateIndex → ModeDensity) i k := normalizedModeProduct (C F i k) (rates V i k)
  change modeSourceNorm s r ((∑ i, ∑ k, (L W i k + R H W i k)) - (∑ i, ∑ k, (L W' i k + R H' W' i k))) ≤ _
  simp_rw [← Finset.sum_sub_distrib]
  refine (modeSourceNorm_sum_le _ s hr _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (modeSourceNorm_sum_le _ s hr _).trans (Finset.sum_le_sum fun k _ => ?_)
  let u' := normalizedProductConstant s * (u * v)
  let du' := normalizedProductConstant s * (u * dv + du * v)
  have hRates' : modeSourceNorm s r (rates W' i k) ≤ u' :=
    (hInner (hW' i) (hW' k)).trans (mul_le_mul_right (mul_le_mul' (hp' i) (hq' k)) _)
  have hdRates : modeSourceNorm s r (rates W i k - rates W' i k) ≤ du' :=
    (normalizedModeProduct_sub_bound hr hInner (hW i) (hW k) (hW' i) (hW' k)
      (hWfin i) (hWfin k) (hWfin' i) (hWfin' k)).trans
       (mul_le_mul_right (add_le_add (mul_le_mul' (hp i) (hdq k)) (mul_le_mul' (hdp i) (hq' k))) _)
  have hM {V : RateIndex → ModeDensity} (hV : ∀ i l, Measurable (V i l)) :=
    normalizedModeProduct_measurable (hV i) (hV k)
  have hFin {V : RateIndex → ModeDensity} (hV : ∀ i l, Measurable (V i l))
      (hCost : ∀ i, modeSourceNorm s 1 (V i) < ∞) : modeSourceNorm s 1 (rates V i k) < ∞ :=
    (normalizedModeProduct_L1 (hV i) (hV k)).trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top) (ENNReal.mul_lt_top (hCost i) (hCost k)))
  have hLsub : L W i k - L W' i k = fun l x =>
      (rateEntryVariation c flatValues j i k : ℂ) * (rates W i k - rates W' i k) l x := by
    funext l x
    simp only [L, Pi.sub_apply, mul_sub]
  have hLbound : modeSourceNorm s r (L W i k - L W' i k) ≤ ‖(rateEntryVariation c flatValues j i k : ℂ)‖ₑ * du' := by
    rw [hLsub, modeSourceNorm_const_mul]
    exact mul_le_mul_right hdRates _
  have hRbound := (normalizedModeProduct_sub_bound hr hOuter (modeTaylorSeries_measurable _ hH) (hM hW)
    (modeTaylorSeries_measurable _ hH') (hM hW') (hCfin i k) (hFin hW hWfin) (hCfin' i k) (hFin hW' hWfin')).trans
      (mul_le_mul_right (add_le_add (mul_le_mul' (hC i k) hdRates) (mul_le_mul' (hdC i k) hRates')) _)
  rw [← sub_add_sub_comm]
  refine (modeSourceNorm_add_le s hr _ _).trans ((add_le_add hLbound hRbound).trans_eq ?_)
  change _ = (‖(rateEntryVariation c flatValues j i k : ℂ)‖ₑ + normalizedProductConstant s * b) * du' +
    normalizedProductConstant s * db * u'
  ring

theorem rateFluxModes_bound {s : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hYoung : ModeYoungBound s 1 p p)
    (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ) {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity}
    (j : AuxiliarySlot × Axis) {b u : ℝ≥0∞} (hH : ∀ i l, Measurable (H i l)) (hW : ∀ i l, Measurable (W i l))
    (hC : ∀ i k, modeSourceNorm s 1 (modeTaylorSeries (a (.inl (i, k))) H) ≤ b)
    (hW' : ∀ i, modeSourceNorm s p (W i) ≤ u) :
    modeSourceNorm s p (rateFluxModes a H W j) ≤
      ∑ i : RateIndex, ∑ k : RateIndex,
        (normalizedProductConstant s * b) * ((‖(rateGradientEntry j i : ℂ)‖ₑ + ‖(rateGradientEntry j k : ℂ)‖ₑ) * u) := by
  let C i k := modeTaylorSeries (a (.inl (i, k))) H
  let L i k : ModeDensity := fun l x => (rateGradientEntry j i : ℂ) * W k l x
  let R i k : ModeDensity := fun l x => (rateGradientEntry j k : ℂ) * W i l x
  change modeSourceNorm s p (∑ i, ∑ k, normalizedModeProduct (C i k) (L i k + R i k)) ≤ _
  refine (modeSourceNorm_sum_le _ s hp _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (modeSourceNorm_sum_le _ s hp _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hmeas (l : ℤ) : Measurable ((L i k + R i k) l) :=
    (measurable_const.mul (hW k l)).add (measurable_const.mul (hW i l))
  have hL : modeSourceNorm s p (L i k) ≤ ‖(rateGradientEntry j i : ℂ)‖ₑ * u := by
    dsimp only [L]
    rw [modeSourceNorm_const_mul]
    exact mul_le_mul_right (hW' k) _
  have hR : modeSourceNorm s p (R i k) ≤ ‖(rateGradientEntry j k : ℂ)‖ₑ * u := by
    dsimp only [R]
    rw [modeSourceNorm_const_mul]
    exact mul_le_mul_right (hW' i) _
  have hWbound := (modeSourceNorm_add_le s hp (L i k) (R i k)).trans ((add_le_add hL hR).trans_eq (add_mul _ _ _).symm)
  refine (hYoung (modeTaylorSeries_measurable (a (.inl (i, k))) hH) hmeas).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right (mul_le_mul' (hC i k) hWbound) _

private theorem linearRate_norm {s : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (j : AuxiliarySlot × Axis)
    (i k : RateIndex) (W : RateIndex → ModeDensity) {u : ℝ≥0∞}
    (hW : ∀ i, modeSourceNorm s p (W i) ≤ u) :
    modeSourceNorm s p
      ((fun l x => (rateGradientEntry j i : ℂ) * W k l x) + (fun l x => (rateGradientEntry j k : ℂ) * W i l x)) ≤
        (‖(rateGradientEntry j i : ℂ)‖ₑ + ‖(rateGradientEntry j k : ℂ)‖ₑ) * u := by
  refine (modeSourceNorm_add_le s hp _ _).trans ?_
  rw [modeSourceNorm_const_mul, modeSourceNorm_const_mul, add_mul]
  exact add_le_add (mul_le_mul_right (hW k) _) (mul_le_mul_right (hW i) _)

set_option maxHeartbeats 1000000 in
theorem rateFluxModes_sub_bound {s : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hYoung : ModeYoungBound s 1 p p)
    (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ) {H H' : ValueIndex → ModeDensity}
    {W W' : RateIndex → ModeDensity} (j : AuxiliarySlot × Axis) {b db u du : ℝ≥0∞}
    (hH : ∀ i l, Measurable (H i l)) (hH' : ∀ i l, Measurable (H' i l))
    (hW : ∀ i l, Measurable (W i l)) (hW' : ∀ i l, Measurable (W' i l))
    (hCfin : ∀ i k, modeSourceNorm s 1 (modeTaylorSeries (a (.inl (i, k))) H) < ∞)
    (hCfin' : ∀ i k, modeSourceNorm s 1 (modeTaylorSeries (a (.inl (i, k))) H') < ∞)
    (hWfin : ∀ i, modeSourceNorm s 1 (W i) < ∞) (hWfin' : ∀ i, modeSourceNorm s 1 (W' i) < ∞)
    (hC : ∀ i k, modeSourceNorm s 1 (modeTaylorSeries (a (.inl (i, k))) H) ≤ b)
    (hdC : ∀ i k, modeSourceNorm s 1
      (modeTaylorSeries (a (.inl (i, k))) H - modeTaylorSeries (a (.inl (i, k))) H') ≤ db)
    (hu : ∀ i, modeSourceNorm s p (W' i) ≤ u) (hdu : ∀ i, modeSourceNorm s p (W i - W' i) ≤ du) :
    modeSourceNorm s p (rateFluxModes a H W j - rateFluxModes a H' W' j) ≤
      ∑ i : RateIndex, ∑ k : RateIndex,
        normalizedProductConstant s * (‖(rateGradientEntry j i : ℂ)‖ₑ + ‖(rateGradientEntry j k : ℂ)‖ₑ) *
          (b * du + db * u) := by
  let C (F : ValueIndex → ModeDensity) i k := modeTaylorSeries (a (.inl (i, k))) F
  let L (V : RateIndex → ModeDensity) (i k : RateIndex) : ModeDensity :=
    (fun l x => (rateGradientEntry j i : ℂ) * V k l x) + (fun l x => (rateGradientEntry j k : ℂ) * V i l x)
  let F (H : ValueIndex → ModeDensity) (V : RateIndex → ModeDensity) (i k : RateIndex) :=
    normalizedModeProduct (C H i k) (L V i k)
  change modeSourceNorm s p ((∑ i, ∑ k, F H W i k) - (∑ i, ∑ k, F H' W' i k)) ≤ _
  simp_rw [← Finset.sum_sub_distrib]
  refine (modeSourceNorm_sum_le _ s hp _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (modeSourceNorm_sum_le _ s hp _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hmeas {V : RateIndex → ModeDensity} (hV : ∀ i l, Measurable (V i l)) (l : ℤ) :
      Measurable (L V i k l) := (measurable_const.mul (hV k l)).add (measurable_const.mul (hV i l))
  have hfin {V : RateIndex → ModeDensity} (hV : ∀ i, modeSourceNorm s 1 (V i) < ∞) :
      modeSourceNorm s 1 (L V i k) < ∞ := by
    have hleft : modeSourceNorm s 1 (fun l x => (rateGradientEntry j i : ℂ) * V k l x) < ∞ := by
      rw [modeSourceNorm_const_mul]
      exact ENNReal.mul_lt_top (by simp) (hV k)
    have hright : modeSourceNorm s 1 (fun l x => (rateGradientEntry j k : ℂ) * V i l x) < ∞ := by
      rw [modeSourceNorm_const_mul]
      exact ENNReal.mul_lt_top (by simp) (hV i)
    exact (modeSourceNorm_add_le s le_rfl _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hleft, hright⟩)
  have hLsub : L W i k - L W' i k = L (W - W') i k := by
    funext l x
    simp only [L, Pi.sub_apply, Pi.add_apply]
    ring
  refine (normalizedModeProduct_sub_bound hp hYoung (modeTaylorSeries_measurable _ hH) (hmeas hW)
    (modeTaylorSeries_measurable _ hH') (hmeas hW') (hCfin i k) (hfin hWfin) (hCfin' i k) (hfin hWfin')).trans ?_
  rw [hLsub]
  refine (mul_le_mul_right (add_le_add
    (mul_le_mul' (hC i k) (linearRate_norm hp j i k (W - W') hdu))
    (mul_le_mul' (hdC i k) (linearRate_norm hp j i k W' hu))) _).trans_eq ?_
  ring

private def modeMagnitude (f : ModeDensity) : ModeDensity := fun l k => (‖f l k‖ : ℝ)

private theorem modeSourceNorm_magnitude (s : ℕ) (p : ℝ≥0∞) {f : ModeDensity}
    (hf : ∀ l, AEStronglyMeasurable (f l) volume) : modeSourceNorm s p (modeMagnitude f) = modeSourceNorm s p f := by
  apply tsum_congr
  intro l
  have hm : AEStronglyMeasurable (modeMagnitude f l) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (hf l).norm
  apply eLpNorm_congr_norm_ae (weightedMode_measurable hm) (weightedMode_measurable (hf l))
  exact Filter.Eventually.of_forall fun k => by
    simp only [norm_weightedMode, modeMagnitude, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

theorem modeSourceNorm_tupleSourceMass_le {s : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : AuxiliarySlot → ModeDensity} {A : ℝ≥0∞} (hf : ∀ j l, AEStronglyMeasurable (f j l) volume)
    (h : ∀ j, modeSourceNorm s p (f j) ≤ A) : modeSourceNorm s p (tupleSourceMass f) ≤ 8 * A := by
  let V (b : Bool) := ∑ i : Axis, modeMagnitude (f (b, some i))
  have he : tupleSourceMass f = modeMagnitude (f (false, none)) + V false + modeMagnitude (f (true, none)) + V true := by
    funext l k
    simp only [tupleSourceMass, symbolTupleOf, V, modeMagnitude, Complex.ofReal_add, Complex.ofReal_sum,
      Pi.add_apply, Finset.sum_apply]
  have hscalar (b : Bool) : modeSourceNorm s p (modeMagnitude (f (b, none))) ≤ A :=
    (modeSourceNorm_magnitude s p (hf (b, none))).trans_le (h (b, none))
  have hvector (b : Bool) : modeSourceNorm s p (V b) ≤ 3 * A := by
    have hsum (i : Axis) : modeSourceNorm s p (modeMagnitude (f (b, some i))) ≤ A :=
      (modeSourceNorm_magnitude s p (hf (b, some i))).trans_le (h (b, some i))
    refine (modeSourceNorm_sum_le _ s hp _).trans ((Finset.sum_le_sum fun i _ => hsum i).trans_eq ?_)
    simp only [Axis, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [he]
  have hsum := (modeSourceNorm_add_le s hp _ _).trans (add_le_add ((modeSourceNorm_add_le s hp _ _).trans
    (add_le_add ((modeSourceNorm_add_le s hp _ _).trans (add_le_add (hscalar false) (hvector false)))
      (hscalar true))) (hvector true))
  exact hsum.trans_eq (by ring)

theorem modeSourceNorm_fluxSourceMass_le {s : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {f : FluxModes} {A : ℝ≥0∞}
    (hf : ∀ i j l, AEStronglyMeasurable (f i j l) volume) (h : ∀ i j, modeSourceNorm s p (f i j) ≤ A) :
    modeSourceNorm s p (fluxSourceMass f) ≤ 24 * A := by
  have he : fluxSourceMass f = ∑ i : Axis, tupleSourceMass (f i) := by
    funext l k
    simp only [fluxSourceMass, Finset.sum_apply]
  rw [he]
  refine (modeSourceNorm_sum_le _ s hp _).trans
    ((Finset.sum_le_sum fun i _ => modeSourceNorm_tupleSourceMass_le hp (hf i) (h i)).trans_eq ?_)
  simp only [Axis, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

end QG.Scalar.Geometry.AuxiliaryPrice
