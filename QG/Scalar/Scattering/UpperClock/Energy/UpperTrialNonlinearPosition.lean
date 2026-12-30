import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearCoefficient
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorPosition
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSquaredSlots

/-! The localized Taylor polarization in the original two occupations. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel
open private trialPairEnergyWeights from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearCoefficient
open private trialSignedScalar from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialPolarization
open private cis_add_delay from QG.Scalar.Scattering.Delay.DelayPairPosition

variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')
variable {n : ℕ} (ε : Fin n → Bool)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => TrialColumnSpace) ℂ)

local notation "r" => Fintype.card (TrialNegativeSlots ε)
local notation "s" => Fintype.card (TrialPositiveSlots ε)

/-- Cartesian matrix element with separated test labels in the two occupations. -/
def trialNonlinearDensity (c : Constants) (d : Spins (r+2)) (e : Spins (s+2))
    (x : Fin (r+2) → Space3 → ℂ) (y : Fin (s+2) → Space3 → ℂ)
    (z : Shell (r+2) × Shell (s+2)) : ℂ :=
  conj (∏ i, x i (z.1 i)) *
    trialLocalizedNonlinearCoeff hg hθm hθ'm hθ hθ' hS ε A c d e z.1 z.2 *
    (∏ i, y i (z.2 i))

private def unlocalizedPair (c : Constants) (θ : Space3 → ℝ) (d e : Component)
    (x y : Space3 → ℂ) (z : Space3 × Space3) : ℂ :=
  (if d = e then (θ z.1 * θ z.2 : ℝ) else 0) *
    (Real.sqrt (c.hbar * ‖z.1‖) * Real.sqrt (c.hbar * ‖z.2‖) : ℝ) *
    (conj (x z.1) * y z.2)

private def localizedPair (c : Constants) (g θ θ' : Space3 → ℝ) (d e : Component)
    (x y : Space3 → ℂ) (z : Space3 × Space3) : ℂ :=
  trialLocalizedGram g θ θ' z.1 z.2 d e *
    (Real.sqrt (c.hbar * ‖z.1‖) * Real.sqrt (c.hbar * ‖z.2‖) : ℝ) *
    (conj (x z.1) * y z.2)

local notation "𝒰" => unlocalizedPair
local notation "𝒱" => localizedPair

private theorem trialSignedTail_prod (x : Fin (r+2) → Space3 → ℂ) (y : Fin (s+2) → Space3 → ℂ)
    (u : Shell (r+2)) (v : Shell (s+2)) :
    (∏ i, trialSignedScalar (ε i) (trialSignedTail ε x y i (trialSignedTail ε u v i))) =
      conj (∏ j : Fin r, x j.succ.succ (u j.succ.succ)) *
        ∏ j : Fin s, y j.succ.succ (v j.succ.succ) := by
  rw [← (trialSignedSlots ε).prod_comp, Fintype.prod_sum_type, map_prod]
  simp [trialSignedTail, trialSignedSlots_negative, trialSignedSlots_positive, trialSignedScalar]

/-- The three position factors give a single signed total-momentum
phase, with the actual Cartesian density for the polarized term.
The unlocalized pair here uses the unnormalized Fourier integral. -/
theorem trialNonlinearDensity_position (hgi : Integrable g) (hθc : Continuous θ)
    {R : ℝ} (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
    (hA : ∀ i, TrialSlotEigen A i (ε i)) (c : Constants) (d : Spins (r+2)) (e : Spins (s+2))
    (x : Fin (r+2) → Space3 → ℂ) (y : Fin (s+2) → Space3 → ℂ)
    (hxm : ∀ i, Measurable (x i)) (hym : ∀ i, Measurable (y i))
    (hxi : ∀ i, Integrable (x i)) (hyi : ∀ i, Integrable (y i)) (b : Space3) :
    (∫ z : Space3 × Space3, cis ⟪b,z.2-z.1⟫_ℝ * 𝒰 c θ (d 0) (e 0) (x 0) (y 0) z) *
      (∫ z : Space3 × Space3, cis ⟪b,z.2-z.1⟫_ℝ * 𝒱 c g θ θ' (d 1) (e 1) (x 1) (y 1) z) *
      A (fun i => ∫ k : Space3, (trialSignedTail ε x y i k * cis ⟪b,k⟫_ℝ) •
        trialTaylorColumn hg hθm hθ'm hθ hθ' hS c (trialSignedTail ε d e i) k) =
      ∫ z : Shell (r+2) × Shell (s+2),
        cis ⟪b,(∑ i, z.2 i) - ∑ i, z.1 i⟫_ℝ *
          trialNonlinearDensity hg hθm hθ'm hθ hθ' hS ε A c d e x y z := by
  have hTailM (i) : Measurable (trialSignedTail ε x y i) := by
    unfold trialSignedTail
    cases (trialSignedSlots ε).symm i
    · exact hxm _
    · exact hym _
  have hTailI (i) : Integrable (trialSignedTail ε x y i) := by
    unfold trialSignedTail
    cases (trialSignedSlots ε).symm i
    · exact hxi _
    · exact hyi _
  rw [trialLocalizedTaylorCoeff_position hg hθm hθ'm hθ hθ' hS hgi hθc hIn c
    (trialSignedTail ε d e) hA (trialSignedTail ε x y) hTailM hTailI b,
    trialSquaredSlots_integral ε]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    dsimp only
    rw [← trialSignedTail_full_sum ε z.1 z.2, inner_add_right, inner_add_right,
      cis_add_delay, cis_add_delay, trialSignedTail_prod]
    simp only [trialNonlinearDensity, trialLocalizedNonlinearCoeff, unlocalizedPair,
      localizedPair, trialPairEnergyWeights, Complex.ofReal_mul]
    rw [Fin.prod_univ_succ (f := fun i => x i (z.1 i)),
      Fin.prod_univ_succ (f := fun i => x i.succ (z.1 i.succ)),
      Fin.prod_univ_succ (f := fun i => y i (z.2 i)),
      Fin.prod_univ_succ (f := fun i => y i.succ (z.2 i.succ))]
    simp only [Fin.succ_zero_eq_one, map_mul]
    ring

end QG.Scalar.Scattering
