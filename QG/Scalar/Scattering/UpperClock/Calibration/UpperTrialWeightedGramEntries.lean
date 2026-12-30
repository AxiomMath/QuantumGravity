import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedCoefficient
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearFockSeries

/-! The weighted six-leg density satisfies the Cartesian row's
regularity and support conditions for the literal Taylor columns. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel
open private trialEnergyPairSignature trialEnergyPairNegative_card trialEnergyPairPositive_card
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedCoefficient
open private trialWeightedForm trialWeightedPairing trialWeightedPairing_smul_left
  trialWeightedPairing_smul_right trialWeightedEnergyTerm_pairing
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedPolarization
open private trialSlotSign from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialPolarization
open private trialNonlinearSpinKernel from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearFockSeries

variable {c : Constants} {g θ θ' w : Space3 → ℝ}
    (hg : Measurable g) (hθm : Measurable θ) (hθ'm : Measurable θ')
    (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1)
    (hS : HasCompactSupport θ') (hw : Measurable w) {W : ℝ} (hwC : ∀ k, |w k| ≤ W)

local notation "ε" => trialEnergyPairSignature
local notation "A" => trialSignatureProject [1,0] ε (trialWeightedForm hw hwC)
private def energyPairNegativeIndex : Fin (Fintype.card (TrialNegativeSlots ε) + 2) → Fin 3 :=
  Fin.cast (by rw [trialEnergyPairNegative_card])

private def energyPairPositiveIndex : Fin (Fintype.card (TrialPositiveSlots ε) + 2) → Fin 3 :=
  Fin.cast (by rw [trialEnergyPairPositive_card])

local notation "ι₋" => energyPairNegativeIndex
local notation "ι₊" => energyPairPositiveIndex
local notation "κ" => trialNonlinearSpinKernel hg hθm hθ'm hθ hθ' hS ε A c

private theorem weightedPairProject_apply (v : Fin 2 → TrialColumnSpace) :
    A v = trialWeightedPairing hw hwC (v 0) (v 1) / 2 := by
  rw [trialWeightedEnergyTerm_signature]
  rfl

/-- The weighted quadratic energy has a single paired representative
with the creation slot first and the annihilation slot second. -/
theorem trialWeightedEnergyTerm_pairedForm :
    (∀ i, TrialSlotEigen A i (ε i)) ∧
      A + trialConjugateForm A = (trialWeightedEnergyTerm hw hwC).form := by
  constructor
  · intro i
    have hi : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases hi i with rfl | rfl
    · intro v q
      simp only [weightedPairProject_apply, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), trialWeightedPairing_smul_left,
        show ε 0 = false by decide, trialSlotSign, Bool.false_eq_true, ite_false, Complex.conj_I]
      ring
    · intro v q
      simp only [weightedPairProject_apply, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), trialWeightedPairing_smul_right,
        show ε 1 = true by decide, trialSlotSign, ite_true]
      ring
  · apply ContinuousMultilinearMap.ext
    intro v
    rw [add_apply, trialConjugateForm_apply, weightedPairProject_apply,
      trialWeightedEnergyTerm_pairing]
    apply Complex.ext <;> simp [Complex.div_re, Complex.div_im] <;> ring

private theorem weightedGuardEntry_eq (d e : Spins 3) (z : Shell 3 × Shell 3) :
    trialLocalizedWeightedGuardCoeff c g θ θ' w z.1 z.2 d e =
      2 * κ (d ∘ ι₋) (e ∘ ι₊) (z.1 ∘ ι₋, z.2 ∘ ι₊) := by
  have h := trialLocalizedWeightedEnergyCoeff hg hθm hθ'm hθ hθ' hS hw hwC c z.1 z.2 d e
  change κ (d ∘ ι₋) (e ∘ ι₊) (z.1 ∘ ι₋, z.2 ∘ ι₊) = _ at h
  rw [h]
  ring

variable (hgi : Integrable g) (hθc : Continuous θ) {D : Set Space3}
    (hD : IsCompact D) (hSupp : Function.support θ' ⊆ D)

include hg hθm hθ'm hθ hθ' hS hw hwC hgi hθc hD hSupp in
/-- The literal weighted Gram entries are continuous in the two external
momentum lists, even for a merely measurable bounded output weight. -/
theorem trialLocalizedWeightedGuardCoeff_continuous (d e : Spins 3) :
    Continuous (fun z : Shell 3 × Shell 3 =>
      trialLocalizedWeightedGuardCoeff c g θ θ' w z.1 z.2 d e) := by
  simp only [weightedGuardEntry_eq hg hθm hθ'm hθ hθ' hS hw hwC]
  have h := trialLocalizedNonlinearCoeff_continuous hg hθm hθ'm hθ hθ' hS ε A hgi hθc hD hSupp c
    (d ∘ ι₋) (e ∘ ι₊)
  refine continuous_const.mul (h.comp ?_)
  exact (continuous_pi fun k => (continuous_apply (ι₋ k)).comp continuous_fst).prodMk
    (continuous_pi fun k => (continuous_apply (ι₊ k)).comp continuous_snd)

variable {R : ℝ} (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)

include hg hθm hθ'm hθ hθ' hS hw hwC hIn in
/-- The taper puts every incoming and outgoing leg in the same physical
frequency ball, with the reserve evaluated at the output of the localization. -/
theorem trialLocalizedWeightedGuardCoeff_support (d e : Spins 3) {z : Shell 3 × Shell 3}
    (hz : trialLocalizedWeightedGuardCoeff c g θ θ' w z.1 z.2 d e ≠ 0) :
    (∀ i, ‖z.1 i‖ ≤ R) ∧ ∀ i, ‖z.2 i‖ ≤ R := by
  have hκ : κ (d ∘ ι₋) (e ∘ ι₊) (z.1 ∘ ι₋, z.2 ∘ ι₊) ≠ 0 := by
    intro h
    exact hz (by rw [weightedGuardEntry_eq hg hθm hθ'm hθ hθ' hS hw hwC, h, mul_zero])
  obtain ⟨h₁, h₂⟩ := trialLocalizedNonlinearCoeff_support hg hθm hθ'm hθ hθ' hS ε A c
    (d ∘ ι₋) (e ∘ ι₊) (z.1 ∘ ι₋) (z.2 ∘ ι₊) hκ
  refine ⟨fun i => ?_, fun i => ?_⟩
  · let k : Fin (Fintype.card (TrialNegativeSlots ε) + 2) :=
      Fin.cast (by rw [trialEnergyPairNegative_card]) i
    have hk : ι₋ k = i := Fin.ext rfl
    exact hIn _ (by simpa only [Function.comp_apply, hk] using h₁ k)
  · let k : Fin (Fintype.card (TrialPositiveSlots ε) + 2) :=
      Fin.cast (by rw [trialEnergyPairPositive_card]) i
    have hk : ι₊ k = i := Fin.ext rfl
    exact hIn _ (by simpa only [Function.comp_apply, hk] using h₂ k)

include hg hθm hθ'm hθ hθ' hS hw hwC hgi hθc hD hSupp hR hIn in
/-- The bounded Cartesian row is available on the entire spin and
momentum domain, including vanishing taper slots. -/
theorem exists_trialLocalizedWeightedGuardCoeff_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d e : Spins 3) (z : Shell 3 × Shell 3),
      ‖trialLocalizedWeightedGuardCoeff c g θ θ' w z.1 z.2 d e‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_trialNonlinearSpinKernel_bound hg hθm hθ'm hθ hθ' hS ε A
    hgi hθc hD hSupp hR hIn c
  refine ⟨2*C, by positivity, fun d e z => ?_⟩
  rw [weightedGuardEntry_eq hg hθm hθ'm hθ hθ' hS hw hwC, norm_mul]
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact
    (mul_le_mul_of_nonneg_left (h (d ∘ ι₋) (e ∘ ι₊) (z.1 ∘ ι₋, z.2 ∘ ι₊))
      (by norm_num : (0 : ℝ) ≤ 2))

end QG.Scalar.Scattering
