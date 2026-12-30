import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSignedSlots
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorCoefficient
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialGramContinuity

/-! The nonlinear localized coefficients with both physical
quadratic factors installed. -/

noncomputable section
open MeasureTheory Set Metric

namespace QG.Scalar.Scattering
open ScalarModel

variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')

/-- The amplitude-to-energy factors on the two outer legs of each
side, which are not among the Taylor columns. -/
private def trialPairEnergyWeights (c : Constants) (k l p q : Space3) : ℝ :=
  Real.sqrt (c.hbar * ‖k‖) * Real.sqrt (c.hbar * ‖l‖) *
    (Real.sqrt (c.hbar * ‖p‖) * Real.sqrt (c.hbar * ‖q‖))

variable {n : ℕ} (ε : Fin n → Bool)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => TrialColumnSpace) ℂ)

local notation "r" => Fintype.card (TrialNegativeSlots ε)
local notation "s" => Fintype.card (TrialPositiveSlots ε)

/-- The signed coefficient from `|u_x(b)|² e(K_b x) R_jᶜ(K_b x)`.
The unlocalized pair's Fourier factors cancel the common-position
constraint factor in this density. The first two pairs remain in
their physical slots and the other slots follow the polarized form. -/
def trialLocalizedNonlinearCoeff (c : Constants)
    (d : Spins (r+2)) (e : Spins (s+2)) (k : Shell (r+2)) (l : Shell (s+2)) : ℂ :=
  (if d 0 = e 0 then (θ (k 0) * θ (l 0) : ℝ) else 0) *
    trialLocalizedGram g θ θ' (k 1) (l 1) (d 1) (e 1) *
    (trialPairEnergyWeights c (k 0) (l 0) (k 1) (l 1) : ℂ) *
    trialLocalizedTaylorCoeff hg hθm hθ'm hθ hθ' hS A c (trialSignedTail ε d e)
      (trialSignedTail ε k l)

theorem trialLocalizedNonlinearCoeff_support (c : Constants)
    (d : Spins (r+2)) (e : Spins (s+2)) (k : Shell (r+2)) (l : Shell (s+2))
    (hz : trialLocalizedNonlinearCoeff hg hθm hθ'm hθ hθ' hS ε A c d e k l ≠ 0) :
    (∀ i, θ (k i) ≠ 0) ∧ ∀ i, θ (l i) ≠ 0 := by
  unfold trialLocalizedNonlinearCoeff at hz
  have hTail := trialLocalizedTaylorCoeff_support hg hθm hθ'm hθ hθ' hS A c
    (trialSignedTail ε d e) (trialSignedTail ε k l) (fun h => hz (by rw [h, mul_zero]))
  constructor
  · intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun m => ?_) j) i
    · intro h
      exact hz (by simp [h])
    · intro h
      change θ (k 1) = 0 at h
      exact hz (by rw [trialLocalizedGram_zero_left g θ θ' h, mul_zero, zero_mul, zero_mul])
    · simpa [trialSignedTail] using hTail (trialSignedSlots ε (Sum.inl m))
  · intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun m => ?_) j) i
    · intro h
      exact hz (by simp [h])
    · intro h
      change θ (l 1) = 0 at h
      exact hz (by rw [trialLocalizedGram_zero_right g θ θ' _ h, mul_zero, zero_mul, zero_mul])
    · simpa [trialSignedTail] using hTail (trialSignedSlots ε (Sum.inr m))

theorem trialLocalizedNonlinearCoeff_continuous {D : Set Space3}
    (hgi : Integrable g) (hθc : Continuous θ) (hD : IsCompact D) (hSupp : Function.support θ' ⊆ D)
    (c : Constants) (d : Spins (r+2)) (e : Spins (s+2)) :
    Continuous (fun z : Shell (r+2) × Shell (s+2) =>
      trialLocalizedNonlinearCoeff hg hθm hθ'm hθ hθ' hS ε A c d e z.1 z.2) := by
  have hk (i : Fin (r+2)) : Continuous (fun z : Shell (r+2) × Shell (s+2) => z.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hl (i : Fin (s+2)) : Continuous (fun z : Shell (r+2) × Shell (s+2) => z.2 i) :=
    (continuous_apply i).comp continuous_snd
  have h₀ : Continuous (fun z : Shell (r+2) × Shell (s+2) =>
      if d 0 = e 0 then θ (z.1 0) * θ (z.2 0) else 0) := by
    by_cases he : d 0 = e 0
    · simp only [ite_eq_left he]
      exact (hθc.comp (hk 0)).mul (hθc.comp (hl 0))
    · simp only [ite_eq_right he]
      exact continuous_const
  have h₁ := (trialLocalizedGram_continuous hg hgi hθc hθ'm hD hSupp hθ hθ' (d 1) (e 1)).comp
    ((hk 1).prodMk (hl 1))
  have h₂ : Continuous (fun z : Shell (r+2) × Shell (s+2) =>
      trialPairEnergyWeights c (z.1 0) (z.2 0) (z.1 1) (z.2 1)) := by
    unfold trialPairEnergyWeights
    unfold ScalarModel.Space3 at *
    fun_prop
  have h₃ : Continuous (fun z : Shell (r+2) × Shell (s+2) => trialSignedTail ε z.1 z.2) := by
    refine continuous_pi fun i => ?_
    unfold trialSignedTail
    cases (trialSignedSlots ε).symm i with
    | inl j => exact hk j.succ.succ
    | inr j => exact hl j.succ.succ
  unfold trialLocalizedNonlinearCoeff
  exact (((Complex.continuous_ofReal.comp h₀).mul h₁).mul
    (Complex.continuous_ofReal.comp h₂)).mul
      ((trialLocalizedTaylorCoeff_continuous hg hθm hθ'm hθ hθ' hS A hgi hθc
        c (trialSignedTail ε d e)).comp h₃)

end QG.Scalar.Scattering
