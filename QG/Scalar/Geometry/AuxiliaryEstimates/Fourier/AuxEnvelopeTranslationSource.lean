import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeTranslationGraph
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceRate

/-! Smooth source translations in the original weighted graph norms. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal ContDiff InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

open private envelopeParameter from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourcePhysicalTranslation
set_option maxHeartbeats 1100000

local instance envelopeTranslationSourceLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem sourceEnvelopeTranslation_exists {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℕ} {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (h₀ : modeSourceNorm s p f < ⊤)
    (hm : ∀ n, sourceMoment s p envelopeFrequency f n < ⊤) :
    ∃ F : (ℝ × Space3) → HarmonicLp p, ContDiff ℝ (∞ : ℕ∞ω) F ∧
      ∀ x l, sourceDensity s (F x) l =ᵐ[volume] envelopeTranslateModes x f l := by
  refine ⟨fun x => sourceTranslation envelopeFrequency measurable_envelopeFrequency hf h₀
    (envelopeParameter x), contDiff_sourceEnvelopeTranslation hf h₀ hm, fun x l => ?_⟩
  refine (sourceDensity_sourceTranslation envelopeFrequency measurable_envelopeFrequency hf h₀
    (envelopeParameter x) l).trans (.of_forall fun k => ?_)
  unfold sourceTranslationModes envelopeTranslateModes
  congr 2
  rw [PiLp.inner_apply, translationArgument, Fintype.sum_option]
  simp only [envelopeFrequency, envelopeParameter, RCLike.inner_apply, conj_trivial, mul_comm]

/-- A translated rate is smooth into the simultaneous L¹ and L² norm
when both sets of frequency moments are finite. -/
theorem contDiff_rateEnvelopeTranslation {s : ℕ} {f : ModeDensity}
    (hf : ∀ l, Measurable (f l))
    (h₁ : modeSourceNorm s 1 f < (∞ : ℝ≥0∞)) (h₂ : modeSourceNorm s 2 f < (∞ : ℝ≥0∞))
    (hm₁ : ∀ n, sourceMoment s 1 envelopeFrequency f n < (∞ : ℝ≥0∞))
    (hm₂ : ∀ n, sourceMoment s 2 envelopeFrequency f n < (∞ : ℝ≥0∞)) :
    ∃ F : (ℝ × Space3) → RateSource, ContDiff ℝ (∞ : ℕ∞ω) F ∧
      ∀ x l, intersectionDensity s (F x) l =ᵐ[volume] envelopeTranslateModes x f l := by
  obtain ⟨F₁, hF₁, hD₁⟩ := sourceEnvelopeTranslation_exists hf h₁ hm₁
  obtain ⟨F₂, hF₂, hD₂⟩ := sourceEnvelopeTranslation_exists hf h₂ hm₂
  let F (x : ℝ × Space3) : RateSource := ⟨(F₁ x, F₂ x), fun l => by
    filter_upwards [(hD₁ x l).trans (hD₂ x l).symm] with k hk
    rw [← congrFun (weightedMode_sourceDensity s (F₁ x) l) k,
      ← congrFun (weightedMode_sourceDensity s (F₂ x) l) k]
    simp only [weightedMode, hk]⟩
  refine ⟨F, contDiffOn_univ.mp (source_pair_smooth isOpen_univ F hF₁.contDiffOn hF₂.contDiffOn), hD₁⟩

end QG.Scalar.Geometry.AuxiliaryPrice
