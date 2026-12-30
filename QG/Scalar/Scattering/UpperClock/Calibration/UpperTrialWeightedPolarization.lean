import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialPolarizationUniqueness
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalWeightedGram

/-! The energy-pair Taylor term has just the two physical
conjugate-linear/linear polarizations. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open QG.Scalar.Fields (waveL2Multiplier)
open private trialSlotSign trialSlotProject trialSlotProject_apply from
  QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialPolarization
open private trialSlotProject_of_eigen from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialPolarizationUniqueness
open private trialLocalGramMultiplier from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalWeightedGram

variable {w : Space3 → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ k, |w k| ≤ C)

private abbrev trialWeightedForm : TrialTaylorForm 2 := (trialWeightedEnergyTerm hw hC).form

private def trialWeightedPairing (u v : TrialColumnSpace) : ℂ :=
  ∑ a : Component, ⟪u a, trialLocalGramMultiplier hw hC (v a)⟫_ℂ

private theorem trialWeightedPairing_smul_left (u v : TrialColumnSpace) (z : ℂ) :
    trialWeightedPairing hw hC (z • u) v = conj z * trialWeightedPairing hw hC u v := by
  simp only [trialWeightedPairing, Pi.smul_apply, inner_smul_left, Finset.mul_sum]

private theorem trialWeightedPairing_smul_right (u v : TrialColumnSpace) (z : ℂ) :
    trialWeightedPairing hw hC u (z • v) = z * trialWeightedPairing hw hC u v := by
  simp only [trialWeightedPairing, Pi.smul_apply, map_smul, inner_smul_right, Finset.mul_sum]

private theorem trialWeightedEnergyTerm_pairing (z : Fin 2 → TrialColumnSpace) :
    (trialWeightedForm hw hC) z = (trialWeightedPairing hw hC (z 0) (z 1)).re := by
  change (trialWeightedEnergyTerm hw hC).form z = _
  rw [trialWeightedEnergyTerm_apply, trialWeightedPairing, Complex.re_sum]
  rfl

private theorem trialWeightedEnergyTerm_project_first (b : Bool) (z : Fin 2 → TrialColumnSpace) :
    trialSlotProject 0 b (trialWeightedForm hw hC) z =
      (if b then conj (trialWeightedPairing hw hC (z 0) (z 1))
        else trialWeightedPairing hw hC (z 0) (z 1)) / 2 := by
  rw [trialSlotProject_apply, trialWeightedEnergyTerm_pairing, trialWeightedEnergyTerm_pairing,
    Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    trialWeightedPairing_smul_left, Complex.conj_I]
  cases b <;> apply Complex.ext <;>
    simp [trialSlotSign, Complex.mul_re, Complex.mul_im]

private theorem trialWeightedEnergyTerm_project_second (b : Bool) :
    TrialSlotEigen (trialSlotProject 0 b (trialWeightedForm hw hC)) 1 (!b) := by
  intro v x
  rw [trialWeightedEnergyTerm_project_first, trialWeightedEnergyTerm_project_first,
    Function.update_self, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    trialWeightedPairing_smul_right]
  cases b <;> simp [trialSlotSign, map_mul, Complex.conj_I] <;> ring

/-- The other two sign patterns vanish. Each physical orientation
has exactly the factor one half before adding its paired adjoint. -/
theorem trialWeightedEnergyTerm_signature (ε : Fin 2 → Bool) (z : Fin 2 → TrialColumnSpace) :
    trialSignatureProject [1,0] ε (trialWeightedForm hw hC) z =
      if ε 1 = !(ε 0) then
        (if ε 0 then conj (trialWeightedPairing hw hC (z 0) (z 1))
          else trialWeightedPairing hw hC (z 0) (z 1)) / 2
      else 0 := by
  change trialSlotProject 1 (ε 1) (trialSlotProject 0 (ε 0)
    (trialWeightedForm hw hC)) z = _
  rw [trialSlotProject_of_eigen _ _ _ (trialWeightedEnergyTerm_project_second hw hC (ε 0))]
  split <;> simp [*, trialWeightedEnergyTerm_project_first]

end QG.Scalar.Scattering
