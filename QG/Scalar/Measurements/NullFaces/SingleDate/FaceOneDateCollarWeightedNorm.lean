import QG.Boson.LabelBounds
import QG.Boson.Motion.Continuity

/-! Weighted component integrals in the original one-particle Hilbert norm. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson
open scoped Classical

namespace QG.Scalar.Laboratory

open private integral_fibreNormSq from QG.Boson.Motion.Continuity

private theorem squareRootWeight_norm_sq {w : Space3 → ℝ} (hw : ∀ k, 0 ≤ w k)
    (f : Amp) (k : Space3) (i : Component) :
    ‖weightAmp (fun k => Real.sqrt (w k)) f k i‖ ^ 2 = w k * ‖f k i‖ ^ 2 := by
  simp only [weightAmp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw k)]

/-- Componentwise weighted Lebesgue control gives the exact squared norm
of the square-root weighted amplitude in the ordinary one-particle space. -/
theorem oneDate_squareRootWeight_norm_sq {w : Space3 → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hm : Measurable w) {f : Amp} (hf : Amplitude f)
    (hInt : ∀ i : Component, Integrable (fun k => w k * ‖f k i‖ ^ 2) volume) :
    Amplitude (weightAmp (fun k => Real.sqrt (w k)) f) ∧
      ‖ampLp (weightAmp (fun k => Real.sqrt (w k)) f)‖ ^ 2 =
        ∑ i : Component, ∫ k, w k * ‖f k i‖ ^ 2 := by
  let g := weightAmp (fun k => Real.sqrt (w k)) f
  have hg : Amplitude g := by
    refine ⟨fun i => ?_, ?_⟩
    · have hWeight : Measurable (fun k => (Real.sqrt (w k) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp hm)
      have hMeas : AEStronglyMeasurable (fun k => g k i) volume :=
        hWeight.aestronglyMeasurable.mul (hf.1 i).aestronglyMeasurable
      exact (memLp_two_iff_integrable_sq_norm hMeas).2 (by
        simpa only [g, squareRootWeight_norm_sq hw] using hInt i)
    · filter_upwards [hf.2] with k hk using screen_smul (Real.sqrt (w k) : ℂ) hk
  refine ⟨hg, ?_⟩
  rw [← integral_fibreNormSq hg]
  simp only [fibreNormSq, g, squareRootWeight_norm_sq hw]
  exact integral_finsetSum _ (fun i _ => hInt i)

/-- The same squared moment bound transfers to a norm bound without any
dimension factor or change of the measure. -/
theorem oneDate_squareRootWeight_norm_le {w : Space3 → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hm : Measurable w) {f : Amp} (hf : Amplitude f)
    (hInt : ∀ i : Component, Integrable (fun k => w k * ‖f k i‖ ^ 2) volume)
    {C : ℝ} (hC : 0 ≤ C) (hBound : (∑ i : Component, ∫ k, w k * ‖f k i‖ ^ 2) ≤ C ^ 2) :
    Amplitude (weightAmp (fun k => Real.sqrt (w k)) f) ∧
    ‖ampLp (weightAmp (fun k => Real.sqrt (w k)) f)‖ ≤ C := by
  obtain ⟨hAmp, hEq⟩ := oneDate_squareRootWeight_norm_sq hw hm hf hInt
  exact ⟨hAmp, (sq_le_sq₀ (norm_nonneg _) hC).1 (hEq.trans_le hBound)⟩

end QG.Scalar.Laboratory
