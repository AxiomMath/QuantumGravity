import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianKernelAdd
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorWickSum

/-! Linearity of a fixed signed polarization through the original
full Fock quantization and the reversed coefficient. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel
open private trialPairedTaylorFockTerm trialPairedTaylorDensity_bound
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorWickSum
open private trialNonlinearSpinKernel trialNonlinearSpinKernel_continuous trialNonlinearSpinKernel_support
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearFockSeries
open private trialReverseSpinKernel_measurable trialReverseSpinKernel_bound trialReverseSpinKernel_support
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPairedFock

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
    {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')
    (hgi : Integrable g) (hθc : Continuous θ) {D : Set Space3} (hD : IsCompact D)
    (hSupp : Function.support θ' ⊆ D) {R : ℝ} (hR : 0 ≤ R)
    (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R) {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L)
    (f : ℝ → ℝ) {n : ℕ} (ε : Fin n → Bool)

local notation "K[" A "]" => trialNonlinearSpinKernel hg hθm hθ'm hθ hθ' hS ε A c
local notation "o" => Fintype.card (TrialNegativeSlots ε)
local notation "i" => Fintype.card (TrialPositiveSlots ε)
local notation "W[" A "]" => trialPairedTaylorFockTerm x hV hg hθm hθ'm hθ hθ' hS
  hgi hθc hD hSupp hR hIn hr hL f ε A

private theorem trialNonlinearSpinKernel_add (A B : TrialTaylorForm n) :
    K[A+B] = K[A]+K[B] := by
  funext d e z
  simp only [trialNonlinearSpinKernel, trialLocalizedNonlinearCoeff, trialLocalizedTaylorCoeff,
    Pi.add_apply, add_apply, mul_add]

variable (A : TrialTaylorForm n)

private abbrev trialSignedTaylorRow : Op x.H :=
  trialWindowedCartesianFockSeries x hV hR
    (fun d e => (trialNonlinearSpinKernel_continuous hg hθm hθ'm hθ hθ' hS ε A
      hgi hθc hD hSupp c d e).measurable)
    (trialPairedTaylorDensity_bound (c := c) hg hθm hθ'm hθ hθ' hS hgi hθc hD hSupp hR hIn ε A).choose_spec.2
    (trialNonlinearSpinKernel_support hg hθm hθ'm hθ hθ' hS ε A hIn c) hr hL f 0

variable {A}
local notation "S[" A "]" => trialSignedTaylorRow x hV hg hθm hθ'm hθ hθ' hS
  hgi hθc hD hSupp hR hIn hr hL f ε A

section Kernel

variable {m n' : ℕ}
  {G₁ G₂ G : Spins (m+2) → Spins (n'+2) → Shell (m+2) × Shell (n'+2) → ℂ}
  {C₁ C₂ C₀ : ℝ}
  (hm₁ : ∀ d e, Measurable (G₁ d e)) (hm₂ : ∀ d e, Measurable (G₂ d e))
  (hm₀ : ∀ d e, Measurable (G d e))
  (hb₁ : ∀ d e z, ‖G₁ d e z‖ ≤ C₁) (hb₂ : ∀ d e z, ‖G₂ d e z‖ ≤ C₂)
  (hb₀ : ∀ d e z, ‖G d e z‖ ≤ C₀)
  (hs₁ : ∀ d e {z}, G₁ d e z ≠ 0 → (∀ k, ‖z.1 k‖ ≤ R) ∧ (∀ k, ‖z.2 k‖ ≤ R))
  (hs₂ : ∀ d e {z}, G₂ d e z ≠ 0 → (∀ k, ‖z.1 k‖ ≤ R) ∧ (∀ k, ‖z.2 k‖ ≤ R))
  (hs₀ : ∀ d e {z}, G d e z ≠ 0 → (∀ k, ‖z.1 k‖ ≤ R) ∧ (∀ k, ‖z.2 k‖ ≤ R))

private theorem trialWindowedCartesianFockSeries_add_of_eq (he : G = G₁+G₂) :
    trialWindowedCartesianFockSeries x hV hR hm₀ hb₀ hs₀ hr hL f 0 =
      trialWindowedCartesianFockSeries x hV hR hm₁ hb₁ hs₁ hr hL f 0 +
      trialWindowedCartesianFockSeries x hV hR hm₂ hb₂ hs₂ hr hL f 0 := by
  subst G
  have h := trialWindowedCartesianFockSeries_add x hV hR hm₁ hm₂ hb₁ hb₂ hs₁ hs₂ hr hL f
  -- The bound used to assemble a fixed kernel has no effect on the column.
  refine Eq.trans ?_ h
  apply ContinuousLinearMap.ext
  intro v
  unfold trialWindowedCartesianFockSeries trialCartesianFockSeries
  congr 2

private theorem trialPairedWindowedFockRow_add_of_eq (he : G = G₁+G₂) :
    trialPairedWindowedFockRow x hV hR hm₀ hb₀ hs₀ hr hL f =
      trialPairedWindowedFockRow x hV hR hm₁ hb₁ hs₁ hr hL f +
      trialPairedWindowedFockRow x hV hR hm₂ hb₂ hs₂ hr hL f := by
  have h₀ := trialWindowedCartesianFockSeries_add_of_eq x hV hR hr hL f
    hm₁ hm₂ hm₀ hb₁ hb₂ hb₀ hs₁ hs₂ hs₀ he
  have he' : trialReverseSpinKernel G = trialReverseSpinKernel G₁ + trialReverseSpinKernel G₂ := by
    subst G
    funext d e z
    exact map_add _ (G₁ e d (z.2,z.1)) (G₂ e d (z.2,z.1))
  have h₁ := trialWindowedCartesianFockSeries_add_of_eq x hV hR hr hL f
    (trialReverseSpinKernel_measurable hm₁) (trialReverseSpinKernel_measurable hm₂)
    (trialReverseSpinKernel_measurable hm₀) (trialReverseSpinKernel_bound hb₁)
    (trialReverseSpinKernel_bound hb₂) (trialReverseSpinKernel_bound hb₀)
    (trialReverseSpinKernel_support hs₁) (trialReverseSpinKernel_support hs₂)
    (trialReverseSpinKernel_support hs₀) he'
  unfold trialPairedWindowedFockRow
  rw [h₀, h₁]
  abel

end Kernel

private theorem trialSignedTaylorRow_add (A B : TrialTaylorForm n) :
    S[A+B] = S[A]+S[B] :=
  trialWindowedCartesianFockSeries_add_of_eq x hV hR hr hL f _ _ _ _ _ _ _ _ _
    (trialNonlinearSpinKernel_add hg hθm hθ'm hθ hθ' hS ε A B)

private theorem trialSignedTaylorRow_zero : S[(0 : TrialTaylorForm n)] = 0 := by
  have h := trialSignedTaylorRow_add x hV hg hθm hθ'm hθ hθ' hS hgi hθc hD hSupp hR hIn hr hL f ε 0 0
  rw [add_zero] at h
  have he := congrArg (fun t : Op x.H => t - S[(0 : TrialTaylorForm n)]) h
  simpa only [sub_self, add_sub_cancel_right] using he.symm

/-- For fixed signs, summing two Taylor forms adds their paired
occupied operators before the full physical energy compression. -/
theorem trialPairedTaylorFockTerm_add (A B : TrialTaylorForm n) :
    W[A+B] = W[A]+W[B] :=
  trialPairedWindowedFockRow_add_of_eq x hV hR hr hL f _ _ _ _ _ _ _ _ _
    (trialNonlinearSpinKernel_add hg hθm hθ'm hθ hθ' hS ε A B)

/-- The zero Taylor form gives the zero paired operator. -/
theorem trialPairedTaylorFockTerm_zero : W[(0 : TrialTaylorForm n)] = 0 := by
  have h := trialPairedTaylorFockTerm_add x hV hg hθm hθ'm hθ hθ' hS hgi hθc hD hSupp hR hIn hr hL f ε 0 0
  rw [add_zero] at h
  have he := congrArg (fun t : Op x.H => t - W[(0 : TrialTaylorForm n)]) h
  simpa only [sub_self, add_sub_cancel_right] using he.symm

end QG.Scalar.Scattering
