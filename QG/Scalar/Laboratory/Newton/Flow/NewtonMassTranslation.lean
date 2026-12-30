import QG.Scalar.Laboratory.Newton.Densities.NewtonWindowShift
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinTaylorTranslation

/-! Translation invariance of the integrated Einstein Taylor mass. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Scattering _root_.QG.Scalar.Geometry Canonical.BH.RegularFlow
open private intensity localDensity from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets

set_option autoImplicit false
set_option synthInstance.maxSize 2048

/-- The original stage bias and the exact Taylor degree N + 2 are both
preserved when shifting the center of the integrated mass. -/
theorem newton_center_mass_translate {η θ θ' : Space3 → ℝ} {A R : ℝ}
    (L : TrialEinsteinCenterOperators η θ θ' A R) (c : Constants) (a : ℝ) (j N : ℕ)
    (b : Space3) {y : Amp} (hy : X 2 y) :
    trialEinsteinCenterMass L c N (trialOrderedStageBeta a j) (trialStrongPoint (X_translate hy b)) =
      trialEinsteinCenterMass L c N (trialOrderedStageBeta a j) (trialStrongPoint hy) := by
  let f := trialEinsteinCenterIntegrand L c N (trialOrderedStageBeta a j) (trialStrongPoint hy)
  change (∫ s, trialEinsteinCenterIntegrand L c N (trialOrderedStageBeta a j)
    (trialStrongPoint (X_translate hy b)) s) = ∫ s, f s
  rw [← integral_sub_right_eq_self f b]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  obtain ⟨hl, he, hs⟩ := L.localize_apply (s - b) hy
  obtain ⟨ht, hte, hts⟩ := L.localize_apply s (X_translate hy b)
  change trialEinsteinCenterIntegrand L c N (trialOrderedStageBeta a j)
    (trialStrongPoint (X_translate hy b)) s =
      trialEinsteinCenterIntegrand L c N (trialOrderedStageBeta a j) (trialStrongPoint hy) (s - b)
  unfold trialEinsteinCenterIntegrand intensity localDensity
  rw [newton_center_wave_translate L hy b s, ← hte, ← he,
    trialEinsteinDensity_physical c N a R j ht hts, trialEinsteinDensity_physical c N a R j hl hs,
    newton_localized_wave_translate (fun r => η (A⁻¹ • r)) θ θ' b s y,
    trialEinsteinBiasedTaylorDensity_translate c a j (N + 2) b hl hs]

end QG.Scalar.Laboratory
