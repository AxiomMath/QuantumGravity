import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceRate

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

def ValueLoadSource : Submodule ℂ (RateSource × BoundedSource) :=
  (((firstSourceCLM 2).comp (ContinuousLinearMap.fst ℂ _ _)) -
    ((firstSourceCLM (∞ : ℝ≥0∞)).comp (ContinuousLinearMap.snd ℂ _ _))).ker

theorem valueLoadSource_mem {u : RateSource × BoundedSource} :
    u ∈ ValueLoadSource ↔ u.1.val.1 = u.2.val.1 := by
  change u.1.val.1 - u.2.val.1 = 0 ↔ u.1.val.1 = u.2.val.1
  exact sub_eq_zero

instance : CompleteSpace ValueLoadSource :=
  (ContinuousLinearMap.isClosed_ker _).completeSpace_coe

def valueLoadDensity (s : ℕ) (u : ValueLoadSource) : ModeDensity :=
  intersectionDensity s u.val.1

theorem valueLoadDensity_eq_bounded (s : ℕ) (u : ValueLoadSource) :
    valueLoadDensity s u = intersectionDensity s u.val.2 :=
  congrArg (sourceDensity s) (valueLoadSource_mem.mp u.property)

theorem valueLoadDensity_price (s : ℕ) (u : ValueLoadSource)
    {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2 ∨ p = (∞ : ℝ≥0∞)) :
    modeSourceNorm s p (valueLoadDensity s u) ≤ ‖u‖ₑ := by
  have hF : ‖u.val.1‖ₑ ≤ ‖u‖ₑ := enorm_le_iff_norm_le.mpr (norm_fst_le u.val)
  have hS : ‖u.val.2‖ₑ ≤ ‖u‖ₑ := enorm_le_iff_norm_le.mpr (norm_snd_le u.val)
  rcases hp with rfl | rfl | rfl
  · unfold valueLoadDensity
    exact (@modeSourceNorm_intersectionDensity_le_one 2 _ s u.val.1).trans hF
  · unfold valueLoadDensity
    exact (@modeSourceNorm_intersectionDensity_le_second 2 _ s u.val.1).trans hF
  · exact (congrArg (modeSourceNorm s (∞ : ℝ≥0∞)) (valueLoadDensity_eq_bounded s u)).trans_le
      ((@modeSourceNorm_intersectionDensity_le_second (∞ : ℝ≥0∞) _ s u.val.2).trans hS)

theorem valueLoadDensity_measurable (s : ℕ) (u : ValueLoadSource) (l : ℤ) :
    Measurable (valueLoadDensity s u l) := by
  unfold valueLoadDensity
  exact @intersectionDensity_measurable 2 _ s u.val.1 l

theorem valueLoad_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) (F : E → ValueLoadSource)
    (h₁ : ContDiffOn ℝ (∞ : ℕ∞ω) (fun x => (F x).val.1) U)
    (h₂ : ContDiffOn ℝ (∞ : ℕ∞ω) (fun x => (F x).val.2) U) :
    ContDiffOn ℝ (∞ : ℕ∞ω) F U :=
  contDiffOn_of_isometric_comp (realIsometry ValueLoadSource.subtypeₗᵢ) hU (h₁.prodMk h₂)

end QG.Scalar.Geometry.AuxiliaryPrice
