import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceTranslation

/-! Independent envelope translations and their physical section. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal ContDiff InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- One dual frequency is the harmonic index and the other three are the
envelope spatial frequencies. -/
def envelopeFrequency : Option Axis → ℤ → Space3 → ℝ
  | none, l, _ => l
  | some i, _, k => k i

theorem measurable_envelopeFrequency (i : Option Axis) (l : ℤ) : Measurable (envelopeFrequency i l) := by
  cases i with
  | none => exact measurable_const
  | some j => exact (continuous_apply j |>.comp (PiLp.continuous_ofLp 2 _)).measurable

private def envelopeParameter (v : ℝ × Space3) : Option Axis → ℝ
  | none => v.1
  | some i => v.2 i

private theorem contDiff_envelopeParameter : ContDiff ℝ (∞ : ℕ∞ω) envelopeParameter := by
  apply contDiff_pi.mpr
  intro i
  cases i with
  | none => exact contDiff_fst
  | some j => exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Axis => ℝ) j).contDiff.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).contDiff).comp contDiff_snd

theorem contDiff_sourceEnvelopeTranslation {s : ℕ} {f : ModeDensity} (hf : ∀ l, Measurable (f l))
    (h₀ : modeSourceNorm s p f < (∞ : ℝ≥0∞))
    (hm : ∀ n, sourceMoment s p envelopeFrequency f n < (∞ : ℝ≥0∞)) :
    ContDiff ℝ (∞ : ℕ∞ω)
      (fun v => sourceTranslation envelopeFrequency measurable_envelopeFrequency hf h₀ (envelopeParameter v)) :=
  (contDiff_sourceTranslation envelopeFrequency measurable_envelopeFrequency hf h₀ hm).comp
    contDiff_envelopeParameter

private theorem envelopeArgument_physical (Q : ℝ) (x : Space3) (f : ModeDensity) :
    sourceTranslationModes envelopeFrequency (envelopeParameter (Q * x 2, x)) f = physicalTranslateModes Q x f := by
  funext l k
  unfold sourceTranslationModes physicalTranslateModes
  congr 2
  rw [PiLp.inner_apply, translationArgument, Fintype.sum_option]
  simp only [envelopeFrequency, envelopeParameter, RCLike.inner_apply, conj_trivial, mul_comm]

/-- The translated physical source depends smoothly on spatial displacement
when all the independent envelope frequency moments are finite. -/
theorem contDiff_sourcePhysicalTranslation (Q : ℝ) {s : ℕ} {f : ModeDensity} (hf : ∀ l, Measurable (f l))
    (h₀ : modeSourceNorm s p f < (∞ : ℝ≥0∞))
    (hm : ∀ n, sourceMoment s p envelopeFrequency f n < (∞ : ℝ≥0∞)) :
    ∃ F : Space3 → HarmonicLp p, ContDiff ℝ (∞ : ℕ∞ω) F ∧
      ∀ x l, sourceDensity s (F x) l =ᵐ[volume] physicalTranslateModes Q x f l := by
  let F := fun x : Space3 => sourceTranslation envelopeFrequency measurable_envelopeFrequency hf h₀
    (envelopeParameter (Q * x 2, x))
  have hCoord : ContDiff ℝ (∞ : ℕ∞ω) (fun x : Space3 => x 2) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Axis => ℝ) 2).contDiff.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).contDiff
  refine ⟨F, (contDiff_sourceEnvelopeTranslation hf h₀ hm).comp
    ((contDiff_const.mul hCoord).prodMk contDiff_id), ?_⟩
  intro x l
  exact (sourceDensity_sourceTranslation envelopeFrequency measurable_envelopeFrequency hf h₀
    (envelopeParameter (Q * x 2, x)) l).trans (EventuallyEq.of_eq (congrFun (envelopeArgument_physical Q x f) l))

end QG.Scalar.Geometry.AuxiliaryPrice
