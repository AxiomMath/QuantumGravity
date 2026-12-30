import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeCauchyRates
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierDevelopedModeSource

/-! All orders of the developed ADM sources on a single low analytic chart. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal NNReal ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private finiteAnalyticMode_retains_series analyticCauchyCoefficient_rate_explicit from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeCauchyRates
open private coefficientTimesRate from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCauchyCoefficientBudget

private theorem modeSourceNorm_one_of_smoothRateEnvelopeOrbit {s : ℕ} {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (h : HasSmoothRateEnvelopeOrbit s f) (m : ℕ) :
    modeSourceNorm m 1 f < ⊤ := by
  obtain ⟨F,hF,hD⟩ := h
  have hFv : ContDiff ℝ (∞ : ℕ∞ω) (fun x => (F x).val) :=
    ((SourceIntersection 2).subtypeL.restrictScalars ℝ).contDiff.comp hF
  exact modeSourceNorm_lt_top_of_smoothEnvelopeOrbit (fun l => (hf l).aestronglyMeasurable)
    ⟨fun x => (F x).val.1,hFv.fst,fun x l =>
      hD x l⟩ m

set_option maxHeartbeats 6000000 in
/-- All the higher weights use one analytic radius at the fixed base order.
The output densities are independent of the order subsequently measured. -/
theorem exists_developedModeSource_all_weights (c : Constants) (s : ℕ) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧
      ∀ (Q : ℝ) (F : ReducedComponent → ModeDensity) (D : ReducedRate → ModeDensity)
        (b : ℝ≥0∞) (z : ℝ → Space3 → ReducedComponent → ℝ)
        (v : ℝ → Space3 → Index → ReducedComponent → ℝ),
        (∀ j l, Measurable (F j l)) → (∀ j l, Measurable (D j l)) →
        b ≤ ε → (∀ j m, modeSourceNorm m 1 (F j) < ⊤) →
        (∀ j, modeSourceNorm s 1 (F j) ≤ b) →
        (∀ j m, modeSourceNorm m 1 (D j) < ⊤) →
        (∀ j m, modeSourceNorm m 2 (D j) < ⊤) →
        (∀ θ x j, evalMode Q (F j) θ x = (z θ x j : ℂ)) →
        (∀ θ x k j, evalMode Q (D (k,j)) θ x = (v θ x k j : ℂ)) →
        ∃ H : ValueIndex → ModeDensity, ∃ W : RateIndex → ModeDensity,
          (∀ j l, Measurable (H j l)) ∧ (∀ j l, Measurable (W j l)) ∧
          (∀ j m, modeSourceNorm m 1 (H j) < ⊤) ∧
          (∀ j m, modeSourceNorm m 1 (W j) < ⊤) ∧
          (∀ j m, modeSourceNorm m 2 (W j) < ⊤) ∧
          (∀ θ x j, evalMode Q (H j) θ x =
            (densityValueOffset (developedDensityValues (z θ x)) j : ℂ)) ∧
          (∀ θ x j, evalMode Q (W j) θ x =
            ((developedDensityRates c (z θ x) (v θ x)).entry j : ℂ)) := by
  let f (i : ValueIndex) (z : ReducedComponent → ℝ) :=
    densityValueOffset (developedDensityValues z) i
  let g (i : RateIndex × ReducedRate) := developedRateCoefficient c i.1 i.2
  obtain ⟨P,r,hr,hPr,K,hK,hf⟩ :=
    finiteAnalyticMode_retains_series s f analyticAt_developedDensityValueOffset
  obtain ⟨T,q,hq,hTq,L,hL,hg⟩ :=
    finiteAnalyticMode_retains_series s g (fun i => analyticAt_developedRateCoefficient c i.1 i.2)
  let A : ℝ≥0∞ := ‖(auxFourierNormalization : ℂ)‖ₑ
  let B : ℝ≥0∞ := normalizedProductConstant s * (Fintype.card ReducedComponent : ℝ≥0∞)
  let C := max 1 (max A B)
  have hC : C < ⊤ := max_lt ENNReal.one_lt_top (max_lt enorm_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top) (by finiteness)))
  have hC₀ : C ≠ 0 := ne_of_gt (zero_lt_one.trans_le (le_max_left _ _))
  let d : ℝ≥0∞ := min (r : ℝ≥0∞) (q : ℝ≥0∞)
  have hd : 0 < d := lt_min (by exact_mod_cast hr) (by exact_mod_cast hq)
  let ε := min 1 ((d / 2) / C)
  have hε : 0 < ε := lt_min zero_lt_one
    (ENNReal.div_pos (ne_of_gt (ENNReal.div_pos hd.ne' (by norm_num))) hC.ne)
  refine ⟨ε,hε,?_⟩
  intro Q F D b z v hFm hDm hb hFall hFb hD₁ hD₂ hFr hDr
  have hbf : b < ⊤ := (hb.trans (min_le_left _ _)).trans_lt ENNReal.one_lt_top
  have hCb : C * b ≤ d / 2 := by
    rw [mul_comm,← ENNReal.le_div_iff_mul_le (Or.inl hC₀) (Or.inl hC.ne)]
    exact hb.trans (min_le_right _ _)
  have hhalf : d / 2 < d := by
    have hdtop : d < ⊤ := (min_le_left _ _).trans_lt ENNReal.coe_lt_top
    have hft : d / 2 < ⊤ := by
      rw [div_eq_mul_inv]
      exact ENNReal.mul_lt_top hdtop (by simp)
    apply (ENNReal.toReal_lt_toReal hft.ne hdtop.ne).mp
    rw [ENNReal.toReal_div]
    have hp := ENNReal.toReal_pos hd.ne' hdtop.ne
    norm_num
    linarith
  have hEval : A * b < d :=
    ((mul_le_mul' (show A ≤ C from (le_max_left A B).trans (le_max_right 1 _)) le_rfl).trans hCb).trans_lt hhalf
  have hTaylor : normalizedProductConstant s * ((Fintype.card ReducedComponent : ℝ≥0∞) * b) < d := by
    rw [← mul_assoc]
    exact ((mul_le_mul' (show B ≤ C from (le_max_right A B).trans (le_max_right 1 _)) le_rfl).trans hCb).trans_lt hhalf
  have hFO (j : ReducedComponent) : HasSmoothEnvelopeOrbit s 1 (F j) :=
    sourceEnvelopeTranslation_exists (hFm j) (hFall j s)
      (sourceMoment_envelope_lt_top_of_all_weights s 1 (hFm j) (fun n => hFall j (s+n)))
  have hDO (j : ReducedRate) : HasSmoothRateEnvelopeOrbit s (D j) :=
    contDiff_rateEnvelopeTranslation (hDm j) (hD₁ j s) (hD₂ j s)
      (sourceMoment_envelope_lt_top_of_all_weights s 1 (hDm j) (fun n => hD₁ j (s+n)))
      (sourceMoment_envelope_lt_top_of_all_weights s 2 (hDm j) (fun n => hD₂ j (s+n)))
  let H (i : ValueIndex) := modeTaylorSeries (coordinateTaylorCoefficient (P i)) F
  have hH (i : ValueIndex) := (hf i).1 F b hFm hFb hbf
    (hEval.le.trans (min_le_left _ _)) (hTaylor.le.trans (min_le_left _ _))
  have hHn (i : ValueIndex) (m : ℕ) : modeSourceNorm m 1 (H i) < ⊤ :=
    modeSourceNorm_lt_top_of_smoothEnvelopeOrbit (fun l => ((hH i).1 l).aestronglyMeasurable)
      (modeTaylorSeries_hasSmoothEnvelopeOrbit (P i) hr (hPr i) hFm hFO hbf hFb
        (hTaylor.trans_le (min_le_left _ _))) m
  let U (i : RateIndex) (j : ReducedRate) :=
    coefficientTimesRate (g (i,j) 0) (modeTaylorSeries (coordinateTaylorCoefficient (T (i,j))) F) (D j)
  have hU (i : RateIndex) (j : ReducedRate) := analyticCauchyCoefficient_rate_explicit
    (hg (i,j)) hL hFm (hDm j) hFb hbf
    (hEval.le.trans (min_le_right _ _)) (hTaylor.le.trans (min_le_right _ _)) (hD₁ j s)
  have hUO (i : RateIndex) (j : ReducedRate) : HasSmoothRateEnvelopeOrbit s (U i j) :=
    coefficientTimesRate_hasSmoothEnvelopeOrbit _
      (modeTaylorSeries_hasSmoothEnvelopeOrbit (T (i,j)) hq (hTq (i,j)) hFm hFO hbf hFb
        (hTaylor.trans_le (min_le_right _ _))) (hDO j)
  have hU₁ (i : RateIndex) (j : ReducedRate) (m : ℕ) : modeSourceNorm m 1 (U i j) < ⊤ :=
    modeSourceNorm_one_of_smoothRateEnvelopeOrbit (hU i j).1 (hUO i j) m
  have hU₂ (i : RateIndex) (j : ReducedRate) (m : ℕ) : modeSourceNorm m 2 (U i j) < ⊤ :=
    modeSourceNorm_two_of_smoothRateEnvelopeOrbit (hU i j).1 (hUO i j) m
  let W (i : RateIndex) : ModeDensity := ∑ j, U i j
  have hWm (i : RateIndex) (l : ℤ) : Measurable (W i l) := by
    have he : W i l = fun x => ∑ j, U i j l x := by
      funext x
      simp only [W,Finset.sum_apply]
    rw [he]
    exact Finset.measurable_sum _ fun j _ => (hU i j).1 l
  refine ⟨H,W,fun j => (hH j).1,hWm,hHn,?_,?_,?_,?_⟩
  · exact fun j m => (modeSourceNorm_sum_le Finset.univ m le_rfl _).trans_lt
      (ENNReal.sum_lt_top.mpr fun k _ => hU₁ j k m)
  · exact fun j m => (modeSourceNorm_sum_le Finset.univ m (by norm_num) _).trans_lt
      (ENNReal.sum_lt_top.mpr fun k _ => hU₂ j k m)
  · intro θ x j
    simpa only [f,developedDensityValueOffset_zero,Complex.ofReal_zero,zero_add] using
      (hH j).2.2 Q θ x (z θ x) (hFr θ x)
  · intro θ x i
    rw [show W i = ∑ j, U i j from rfl,
      evalMode_sum (s := s) (U i) Q θ x
        (fun j l => ((hU i j).1 l).aestronglyMeasurable) (fun j => hU₁ i j s),
      developedDensityRates_entry_expand,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [(hU i j).2.2 Q θ x (z θ x) (hFr θ x), show j = (j.1,j.2) from by cases j; rfl,
      hDr,Complex.ofReal_mul]

end QG.Scalar.Geometry.AuxiliaryPrice
