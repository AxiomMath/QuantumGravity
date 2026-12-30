import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinTaylorTranslation
import QG.Boson.AmpSpace

/-! The polarized Taylor list and bias in the recentered physical density. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false

/-- The recentered column energy times the biased Taylor list gives the
degree-`j^4` physical density at the original wave. -/
theorem newton_taylor_density (c : Constants) (R a : ℝ) (j : ℕ) (b : Space3)
    {y : Amp} (hy : X 2 y)
    (hs : ∀ᵐ k ∂volume, k ∉ Metric.closedBall (0 : Space3) R → y k = 0) :
    let v := coordinates 0 (DS.translate (-b) y)
    let ps := trialEinsteinTaylorTerms c (trialEinsteinStrongShear c) (trialStrongCoordinates R) (j ^ 4)
    (trialFreeColumnEnergy v : ℂ) * (((trialOrderedStageBeta a j * trialFreeColumnEnergy v : ℝ) : ℂ) +
      (ps.map fun p => (p.polarization.map fun e => (e.2 + trialConjugateForm e.2) (fun _ => v)).sum).sum) =
      (trialEinsteinBiasedTaylorDensity c R a j (j ^ 4) y : ℂ) := by
  dsimp only
  have hAmp := (amplitude_norm_of_X (X_translate hy (-b))).1
  have hEnergy : trialFreeColumnEnergy (coordinates 0 (DS.translate (-b) y)) =
      normAmp (DS.translate (-b) y) ^ 2 := by
    rw [trialFreeColumnEnergy_physical hAmp, pair_norm_sq hAmp, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [trialEinsteinTaylorTerms_cutoff, hEnergy,
    ← trialEinsteinBiasedTaylorDensity_translate c a j (j ^ 4) (-b) hy hs]
  simp only [trialEinsteinBiasedTaylorDensity, Complex.ofReal_mul, Complex.ofReal_add, add_comm]

end QG.Scalar.Fields
