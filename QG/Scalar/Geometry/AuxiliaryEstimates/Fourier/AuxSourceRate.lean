import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceMixedProduct
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourcePhysicalTranslation
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSmoothIsometry

/-! The rate, value-load and flux-load source norms used by the auxiliary
inverse. All integrability coordinates represent one density. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

set_option maxHeartbeats 1100000

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩

abbrev RateSource := SourceIntersection 2
abbrev BoundedSource := SourceIntersection (∞ : ℝ≥0∞)

def firstSourceCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] : SourceIntersection p →L[ℂ] HarmonicLp 1 :=
  (ContinuousLinearMap.fst ℂ _ _).comp (SourceIntersection p).subtypeL

/-- A coefficient in weighted L¹ can act in either order of the
two-integrability convolution. -/
def diagonalSourceCLM : HarmonicLp 1 →L[ℂ] SourceIntersection 1 :=
  ((ContinuousLinearMap.id ℂ _).prod (ContinuousLinearMap.id ℂ _)).codRestrict
    (SourceIntersection 1) (fun _ _ => EventuallyEq.rfl)

def realIsometry {F G : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
    (I : F →ₗᵢ[ℂ] G) : F →ₗᵢ[ℝ] G where
  toLinearMap := I.toLinearMap.restrictScalars ℝ
  norm_map' := I.norm_map

theorem source_pair_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set E} (hU : IsOpen U)
    (F : E → SourceIntersection p)
    (h₁ : ContDiffOn ℝ (∞ : ℕ∞ω) (fun x => (F x).val.1) U)
    (h₂ : ContDiffOn ℝ (∞ : ℕ∞ω) (fun x => (F x).val.2) U) :
    ContDiffOn ℝ (∞ : ℕ∞ω) F U :=
  contDiffOn_of_isometric_comp (realIsometry (SourceIntersection p).subtypeₗᵢ) hU (h₁.prodMk h₂)

/-- A translated rate is smooth into the simultaneous L¹ and L² norm
when both sets of frequency moments are finite. -/
theorem contDiff_ratePhysicalTranslation (Q : ℝ) {s : ℕ} {f : ModeDensity}
    (hf : ∀ l, Measurable (f l))
    (h₁ : modeSourceNorm s 1 f < (∞ : ℝ≥0∞)) (h₂ : modeSourceNorm s 2 f < (∞ : ℝ≥0∞))
    (hm₁ : ∀ n, sourceMoment s 1 envelopeFrequency f n < (∞ : ℝ≥0∞))
    (hm₂ : ∀ n, sourceMoment s 2 envelopeFrequency f n < (∞ : ℝ≥0∞)) :
    ∃ F : Space3 → RateSource, ContDiff ℝ (∞ : ℕ∞ω) F ∧
      ∀ x l, intersectionDensity s (F x) l =ᵐ[volume] physicalTranslateModes Q x f l := by
  obtain ⟨F₁, hF₁, hD₁⟩ := contDiff_sourcePhysicalTranslation Q hf h₁ hm₁
  obtain ⟨F₂, hF₂, hD₂⟩ := contDiff_sourcePhysicalTranslation Q hf h₂ hm₂
  let F (x : Space3) : RateSource := ⟨(F₁ x, F₂ x), fun l => by
    filter_upwards [(hD₁ x l).trans (hD₂ x l).symm] with k hk
    rw [← congrFun (weightedMode_sourceDensity s (F₁ x) l) k,
      ← congrFun (weightedMode_sourceDensity s (F₂ x) l) k]
    simp only [weightedMode, hk]⟩
  refine ⟨F, contDiffOn_univ.mp (source_pair_smooth isOpen_univ F hF₁.contDiffOn hF₂.contDiffOn), hD₁⟩

end QG.Scalar.Geometry.AuxiliaryPrice
