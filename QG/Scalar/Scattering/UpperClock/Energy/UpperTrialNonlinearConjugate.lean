import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearCoefficient
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPairedPolarization
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSignedSlotReverse

/-! The opposite polarization of the real Taylor form is its exact
conjugate-transpose Cartesian density with the reversed tail order. -/

noncomputable section
open Function MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel
open private reversedTrialSigns from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSignedSlotReverse
open private trialPairEnergyWeights from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearCoefficient

variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')
variable {n : ℕ} (ε : Fin n → Bool)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => TrialColumnSpace) ℂ)

local notation "o" => Fintype.card (TrialNegativeSlots ε)
local notation "i" => Fintype.card (TrialPositiveSlots ε)
local notation "a" => trialRelabelTail (trialReverseNegativeSlots ε)
local notation "b" => trialRelabelTail (trialReversePositiveSlots ε)

/-- The two quadratic pairs retain their physical slots on both
sides. Only the tails are reindexed by the reversed polarization. -/
theorem trialLocalizedNonlinearCoeff_conj (c : Constants)
    (d : Spins (o+2)) (e : Spins (i+2)) (k : Shell (o+2)) (l : Shell (i+2)) :
    conj (trialLocalizedNonlinearCoeff hg hθm hθ'm hθ hθ' hS ε A c d e k l) =
      trialLocalizedNonlinearCoeff hg hθm hθ'm hθ hθ' hS (reversedTrialSigns ε)
        (trialConjugateForm A) c (e ∘ a) (d ∘ b) (l ∘ a) (k ∘ b) := by
  have hSpin : (if d 0 = e 0 then θ (k 0) * θ (l 0) else (0 : ℝ)) =
      (if e 0 = d 0 then θ (l 0) * θ (k 0) else (0 : ℝ)) := by
    by_cases h : d 0 = e 0
    · simp [h, mul_comm]
    · simp [h, Ne.symm h]
  have hEnergy : trialPairEnergyWeights c (k 0) (l 0) (k 1) (l 1) =
      trialPairEnergyWeights c (l 0) (k 0) (l 1) (k 1) := by
    unfold trialPairEnergyWeights
    ring
  simp only [trialLocalizedNonlinearCoeff, map_mul, trialLocalizedGram_conj,
    Complex.conj_ofReal, Function.comp_apply, trialRelabelTail_zero, trialRelabelTail_one,
    trialSignedTail_reverse, hSpin, hEnergy, trialLocalizedTaylorCoeff, trialConjugateForm_apply]
  rfl

end QG.Scalar.Scattering
