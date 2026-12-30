import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedPolarization
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalTripleGram

/-! The surviving signature gives the literal six-leg coefficient. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate Classical

namespace QG.Scalar.Scattering
open ScalarModel
open private trialWeightedForm trialWeightedPairing from
  QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedPolarization
open private trialPairEnergyWeights from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearCoefficient

variable {g θ θ' w : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')
    (hw : Measurable w) {C : ℝ} (hC : ∀ k, |w k| ≤ C)
    (c : Constants)

private theorem trialWeightedPairing_columns (k l : Space3) (d e : Component) :
    trialWeightedPairing hw hC (trialTaylorColumn hg hθm hθ'm hθ hθ' hS c d k)
      (trialTaylorColumn hg hθm hθ'm hθ hθ' hS c e l) =
      (Real.sqrt (c.hbar * ‖k‖) : ℂ) * (Real.sqrt (c.hbar * ‖l‖) : ℂ) *
        trialLocalizedWeightedGram g θ θ' w k l d e := by
  rw [← trialLocalizedWeightedGram_inner hg hθm hθ'm hθ hθ' hS hw hC, Finset.mul_sum]
  unfold trialWeightedPairing
  apply Finset.sum_congr rfl
  intro a _
  simp only [trialTaylorColumn, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  ring

private def trialEnergyPairSignature (i : Fin 2) : Bool := i = 1

private theorem trialEnergyPairNegative_card :
    Fintype.card (TrialNegativeSlots trialEnergyPairSignature) = 1 := by decide

private theorem trialEnergyPairPositive_card :
    Fintype.card (TrialPositiveSlots trialEnergyPairSignature) = 1 := by decide

private theorem trialEnergyPairSignedTail {E : Type*}
    (k : Fin (Fintype.card (TrialNegativeSlots trialEnergyPairSignature)+2) → E)
    (l : Fin (Fintype.card (TrialPositiveSlots trialEnergyPairSignature)+2) → E) :
    trialSignedTail trialEnergyPairSignature k l = ![k 2,l 2] := by
  let ε := trialEnergyPairSignature
  let e := trialSignedSlots ε
  have hz (i : Fin 2) : ε i = false → i = 0 := by
    fin_cases i <;> decide
  have hh (i : Fin 2) : ε i = true → i = 1 := by
    fin_cases i <;> decide
  have h₀ : e (Sum.inl ⟨0, by rw [trialEnergyPairNegative_card]; decide⟩) = 0 :=
    hz _ (trialSignedSlots_negative ε _)
  have h₁ : e (Sum.inr ⟨0, by rw [trialEnergyPairPositive_card]; decide⟩) = 1 :=
    hh _ (trialSignedSlots_positive ε _)
  funext i
  fin_cases i
  · unfold trialSignedTail
    change Sum.elim _ _ (e.symm 0) = _
    rw [← h₀, Equiv.symm_apply_apply]
    rfl
  · unfold trialSignedTail
    change Sum.elim _ _ (e.symm 1) = _
    rw [← h₁, Equiv.symm_apply_apply]
    rfl

private theorem trialEnergyPairSignature_eval (v : Fin 2 → TrialColumnSpace) :
    trialSignatureProject [1,0] trialEnergyPairSignature (trialWeightedForm hw hC) v =
      trialWeightedPairing hw hC (v 0) (v 1) / 2 := by
  rw [trialWeightedEnergyTerm_signature]
  rfl

/-- In the physical orientation the signature projection is one half
the weighted removal Gram, including the two unchanged quadratic factors. -/
theorem trialLocalizedWeightedEnergyCoeff (k l : Shell 3) (d e : Spins 3) :
    trialLocalizedNonlinearCoeff hg hθm hθ'm hθ hθ' hS trialEnergyPairSignature
      (trialSignatureProject [1,0] trialEnergyPairSignature (trialWeightedForm hw hC)) c
      (fun i => d (Fin.cast (by rw [trialEnergyPairNegative_card]) i))
      (fun i => e (Fin.cast (by rw [trialEnergyPairPositive_card]) i))
      (fun i => k (Fin.cast (by rw [trialEnergyPairNegative_card]) i))
      (fun i => l (Fin.cast (by rw [trialEnergyPairPositive_card]) i)) =
      trialLocalizedWeightedGuardCoeff c g θ θ' w k l d e / 2 := by
  unfold trialLocalizedNonlinearCoeff trialLocalizedTaylorCoeff
  rw [trialEnergyPairSignedTail, trialEnergyPairSignedTail, trialEnergyPairSignature_eval]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  change _ * _ * _ * (trialWeightedPairing hw hC
    (trialTaylorColumn hg hθm hθ'm hθ hθ' hS c (d 2) (k 2))
    (trialTaylorColumn hg hθm hθ'm hθ hθ' hS c (e 2) (l 2)) / 2) = _
  rw [trialWeightedPairing_columns hg hθm hθ'm hθ hθ' hS hw hC c]
  unfold trialLocalizedWeightedGuardCoeff trialPairEnergyWeights
  rw [Fin.prod_univ_three]
  have h₀ {n : ℕ} [NeZero n] (hn : n = 3) : Fin.cast hn 0 = 0 := Fin.ext rfl
  have h₁ {n : ℕ} [NeZero n] (hn : n = 3) : Fin.cast hn 1 = 1 := by
    subst n
    rfl
  simp only [h₀, h₁, Complex.ofReal_mul]
  ring

end QG.Scalar.Scattering
