import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockMomentum
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearConjugate
import QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

/-! Opposite polarizations in the localized real Taylor polynomial are
paired on the physical Fock space with both count windows in place. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellFrame
open private times_le_cocompact from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
open private trialNonlinearSpinKernel trialNonlinearSpinKernel_continuous trialNonlinearSpinKernel_support
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearFockSeries
open private reversedTrialSigns from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSignedSlotReverse

section Kernel

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
variable {m n : ℕ} {R C : ℝ}
variable {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
variable (hR : 0 ≤ R) (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
variable {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1)

include hmK in
private theorem trialReverseSpinKernel_measurable (d e) :
    Measurable (trialReverseSpinKernel K d e) :=
  Complex.continuous_conj.measurable.comp ((hmK e d).comp measurable_swap)

include hC in
private theorem trialReverseSpinKernel_bound (d e z) : ‖trialReverseSpinKernel K d e z‖ ≤ C := by
  simpa only [trialReverseSpinKernel, trialReverseKernel, Complex.norm_conj] using hC e d (z.2, z.1)

include hK in
private theorem trialReverseSpinKernel_support (d e) {z}
    (hz : trialReverseSpinKernel K d e z ≠ 0) :
    (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R) := by
  have hs := hK e d (z := (z.2, z.1)) (fun he => hz (by simp [trialReverseSpinKernel, trialReverseKernel, he]))
  exact ⟨hs.2, hs.1⟩

local notation "T" => trialWindowedCartesianFockSeries x hV hR hmK hC hK hr hL f
local notation "Tᵣ" => trialWindowedCartesianFockSeries x hV hR
  (trialReverseSpinKernel_measurable hmK) (trialReverseSpinKernel_bound hC)
  (trialReverseSpinKernel_support hK) hr hL f

/-- A paired term uses the literal Cartesian kernel and its reversed
momenta and spins, with the same count multiplier on the two ends. -/
def trialPairedWindowedFockRow : Op x.H := T 0 + Tᵣ 0

include hf in
theorem trialPairedWindowedFockRow_selfAdjoint :
    IsSelfAdjoint (trialPairedWindowedFockRow x hV hR hmK hC hK hr hL f) := by
  have h := trialWindowedCartesianFockSeries_adjoint x hV hR hmK hC hK hr hL f hf
    (trialReverseSpinKernel_measurable hmK) (trialReverseSpinKernel_bound hC)
    (trialReverseSpinKernel_support hK)
  rw [trialPairedWindowedFockRow, ← h]
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
  rw [map_add, ContinuousLinearMap.adjoint_adjoint, add_comm]

include hf in
theorem trialPairedWindowedFockRow_norm_le :
    ‖trialPairedWindowedFockRow x hV hR hmK hC hK hr hL f‖ ≤
      2 * trialAnnularRowPrice L (m+2) (n+2) (trialCartesianSpinPrice m n R C) := by
  have h := trialWindowedCartesianFockSeries_adjoint x hV hR hmK hC hK hr hL f hf
    (trialReverseSpinKernel_measurable hmK) (trialReverseSpinKernel_bound hC)
    (trialReverseSpinKernel_support hK)
  rw [trialPairedWindowedFockRow, ← h, two_mul]
  refine (norm_add_le _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact add_le_add (trialWindowedCartesianFockSeries_norm_le x hV hR hmK hC hK hr hL f hf 0)
    (trialWindowedCartesianFockSeries_norm_le x hV hR hmK hC hK hr hL f hf 0)

include hf in
theorem trialPairedWindowedFockRow_spatial {B : Set Space3} (hB : MeasurableSet B) :
    Commute (trialPairedWindowedFockRow x hV hR hmK hC hK hr hL f)
      (x.F.charge.P (Prod.snd ⁻¹' B)) := by
  unfold trialPairedWindowedFockRow
  exact (trialWindowedCartesianFockSeries_spatial x hV hB hR hmK hC hK hr hL f hf 0).add_left
    (trialWindowedCartesianFockSeries_spatial x hV hB hR
      (trialReverseSpinKernel_measurable hmK) (trialReverseSpinKernel_bound hC)
      (trialReverseSpinKernel_support hK) hr hL f hf 0)

include hf in
theorem trialPairedWindowedFockRow_decayOnFree (ϑ : Cutoff) :
    decaysOnFree x (trialPairedWindowedFockRow x hV hR hmK hC hK hr hL f) := by
  intro out v
  have h := (trialWindowedCartesianFockSeries_decayOnFree x hV hR hmK hC hK hr hL f hf ϑ v).add
    (trialWindowedCartesianFockSeries_decayOnFree x hV hR (trialReverseSpinKernel_measurable hmK)
      (trialReverseSpinKernel_bound hC) (trialReverseSpinKernel_support hK) hr hL f hf ϑ v)
  simpa only [trialPairedWindowedFockRow, add_apply, Pi.add_apply, add_zero, ScalarModel.times]
    using h.mono_left (times_le_cocompact out)

end Kernel

section Taylor

variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')
variable {n : ℕ} (ε : Fin n → Bool)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => TrialColumnSpace) ℂ) (c : Constants)

local notation "o" => Fintype.card (TrialNegativeSlots ε)
local notation "i" => Fintype.card (TrialPositiveSlots ε)
local notation "a" => trialRelabelTail (trialReverseNegativeSlots ε)
local notation "b" => trialRelabelTail (trialReversePositiveSlots ε)

/-- The literal reversed Fock-row density is the opposite Taylor
polarization on relabelled tails, preserving both quadratic pairs. -/
theorem trialReverseSpinKernel_nonlinear (d : Spins (i+2)) (e : Spins (o+2))
    (z : Shell (i+2) × Shell (o+2)) :
    trialReverseSpinKernel (trialNonlinearSpinKernel hg hθm hθ'm hθ hθ' hS ε A c) d e z =
      trialLocalizedNonlinearCoeff hg hθm hθ'm hθ hθ' hS (reversedTrialSigns ε)
        (trialConjugateForm A) c (d ∘ a) (e ∘ b) (z.1 ∘ a) (z.2 ∘ b) :=
  trialLocalizedNonlinearCoeff_conj hg hθm hθ'm hθ hθ' hS ε A c e d z.2 z.1

end Taylor

end QG.Scalar.Scattering
