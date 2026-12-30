import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedGramEntries
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinTaylor

/-! The selected weighted signature and its value on a repeated column. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Scattering
open private trialEnergyPairSignature
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedCoefficient
open private trialWeightedForm
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedPolarization

set_option autoImplicit false

/-- Pairing the selected signature with its conjugate gives the weighted
quadratic energy on equal columns. -/
theorem newton_weighted_value {w : Space3 → ℝ} {M : ℝ}
    (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M) (v : TrialColumnSpace) :
    let A := trialSignatureProject [1, 0] trialEnergyPairSignature (trialWeightedForm hw hwC)
    (A + trialConjugateForm A) (fun _ => v) =
      ((∑ i : Component, ∫ k, w k * ‖v i k‖ ^ 2 : ℝ) : ℂ) := by
  dsimp only
  rw [(trialWeightedEnergyTerm_pairedForm hw hwC).2]
  exact trialWeightedEnergyTerm_diagonal hw hwC v

/-- A constant frequency weight multiplies the free quadratic energy. -/
theorem newton_constant_weight (β : ℝ) (v : TrialColumnSpace) :
    (∑ i : Component, ∫ k, β * ‖v i k‖ ^ 2) = β * trialFreeColumnEnergy v := by
  rw [trialFreeColumnEnergy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  congr 1
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (v i) (v i))]
  exact integral_congr_ae (ae_of_all _ fun k => norm_sq_eq_re_inner (𝕜 := ℂ) (v i k))

end QG.Scalar.Fields
