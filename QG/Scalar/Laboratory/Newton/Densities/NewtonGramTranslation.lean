import QG.Scalar.Laboratory.Newton.Densities.NewtonWindowShift
import QG.Scalar.Laboratory.Newton.Densities.NewtonCenterGram
import QG.Scalar.Laboratory.Newton.Densities.NewtonGramDensity

/-! Translation invariance of the integrated weighted removal Gram. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Scattering _root_.QG.Scalar.Geometry Canonical.BH.RegularFlow
open private gramWeight from QG.Scalar.Laboratory.Newton.Densities.NewtonGramDensity
open private localized_weighted_energy from QG.Scalar.Laboratory.Newton.Densities.NewtonCenterGram
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private pairAmp_translate_self from QG.Scalar.Geometry.Dirichlet.PositionOrbit
open private translate_cancel from QG.Scalar.Geometry.Dirichlet.TranslationLaw

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private theorem gramDensity_translate {w : Space3 → ℝ} {M : ℝ}
    (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M) {y : Amp} (hy : X 2 y) (b : Space3) :
    newtonGramDensity hw hwC (trialStrongPoint (X_translate hy b)) =
      newtonGramDensity hw hwC (trialStrongPoint hy) := by
  have hNorm : normAmp (DS.translate b y) = normAmp y := by
    unfold normAmp
    rw [pairAmp_translate_self]
  have hFree : strongFree (trialStrongPoint (X_translate hy b)) = strongFree (trialStrongPoint hy) := by
    simp only [strongFree_weakNorm, weakNorm_physical, hNorm]
  have hZero : DS.translate (0 : Space3) y = y := by
    funext k
    simp [DS.translate, cis]
  have hWeight : gramWeight hw hwC (trialStrongPoint (X_translate hy b)) =
      gramWeight hw hwC (trialStrongPoint hy) := by
    unfold gramWeight
    rw [← localized_weighted_energy hw hwC (X_translate hy b) b,
      ← localized_weighted_energy hw hwC hy 0, translate_cancel, neg_zero, hZero]
  unfold newtonGramDensity
  rw [hFree, hWeight]

/-- Both quadratic factors in the removal Gram are invariant after the
shift of the inverse Fourier evaluation and the localizer center. -/
theorem newton_center_gram_translate {η θ θ' : Space3 → ℝ} {A R : ℝ}
    (L : TrialEinsteinCenterOperators η θ θ' A R)
    {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M)
    (b : Space3) {y : Amp} (hy : X 2 y) :
    newtonCenterGram L hw hwC (trialStrongPoint (X_translate hy b)) =
      newtonCenterGram L hw hwC (trialStrongPoint hy) := by
  let f (s : Space3) := ‖L.wave s (trialStrongPoint hy)‖ ^ 2 *
    newtonGramDensity hw hwC (L.localize s (trialStrongPoint hy))
  change (∫ s, ‖L.wave s (trialStrongPoint (X_translate hy b))‖ ^ 2 *
    newtonGramDensity hw hwC (L.localize s (trialStrongPoint (X_translate hy b)))) = ∫ s, f s
  rw [← integral_sub_right_eq_self f b]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  obtain ⟨hl, he, _⟩ := L.localize_apply (s - b) hy
  obtain ⟨ht, hte, _⟩ := L.localize_apply s (X_translate hy b)
  have hp : trialStrongPoint ht = trialStrongPoint (X_translate hl b) :=
    Subtype.ext (congrArg (coordinates 2)
      (newton_localized_wave_translate (fun r => η (A⁻¹ • r)) θ θ' b s y))
  change ‖L.wave s (trialStrongPoint (X_translate hy b))‖ ^ 2 *
    newtonGramDensity hw hwC (L.localize s (trialStrongPoint (X_translate hy b))) =
      ‖L.wave (s - b) (trialStrongPoint hy)‖ ^ 2 *
        newtonGramDensity hw hwC (L.localize (s - b) (trialStrongPoint hy))
  rw [newton_center_wave_translate L hy b s, ← hte, ← he, hp, gramDensity_translate hw hwC hl b]

end QG.Scalar.Laboratory
