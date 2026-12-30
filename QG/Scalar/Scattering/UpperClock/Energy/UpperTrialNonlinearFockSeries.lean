import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearRow
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockFree

/-! The polarized Taylor coefficient with both physical quadratic factors
gives one divided Wick operator on the full occupation space. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open private trialNonlinearRowSupport from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearRow

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
variable {V : Set Space3} (hV : MeasurableSet V)
variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')
variable {n : ℕ} (ε : Fin n → Bool)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => TrialColumnSpace) ℂ)
variable {D : Set Space3} (hgi : Integrable g) (hθc : Continuous θ)
    (hD : IsCompact D) (hSupp : Function.support θ' ⊆ D)
    {R : ℝ} (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
    (c : Constants)

local notation "o" => Fintype.card (TrialNegativeSlots ε)
local notation "i" => Fintype.card (TrialPositiveSlots ε)

private def trialNonlinearSpinKernel (d : Spins (o+2)) (e : Spins (i+2))
    (z : Shell (o+2) × Shell (i+2)) : ℂ :=
  trialLocalizedNonlinearCoeff hg hθm hθ'm hθ hθ' hS ε A c d e z.1 z.2

local notation "κ" => trialNonlinearSpinKernel hg hθm hθ'm hθ hθ' hS ε A c

include hgi hθc hD hSupp in
private theorem trialNonlinearSpinKernel_continuous (d : Spins (o+2)) (e : Spins (i+2)) :
    Continuous (κ d e) :=
  trialLocalizedNonlinearCoeff_continuous hg hθm hθ'm hθ hθ' hS ε A hgi hθc hD hSupp c d e

include hgi hθc hD hSupp hR hIn in
theorem exists_trialNonlinearSpinKernel_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d e z, ‖κ d e z‖ ≤ C := by
  let W : Set (Shell (o+2) × Shell (i+2)) := closedBall 0 R ×ˢ closedBall 0 R
  have hW : IsCompact W := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let cost (z : Shell (o+2) × Shell (i+2)) : ℝ := ∑ d, ∑ e, ‖κ d e z‖
  have hc : Continuous cost := continuous_finsetSum _ fun d _ =>
    continuous_finsetSum _ fun e _ =>
      (trialNonlinearSpinKernel_continuous hg hθm hθ'm hθ hθ' hS ε A hgi hθc hD hSupp c d e).norm
  obtain ⟨M, hM⟩ := hW.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro d e z
  by_cases hz : κ d e z = 0
  · rw [hz, norm_zero]
    exact le_max_right _ _
  have h := trialNonlinearRowSupport hg hθm hθ'm hθ hθ' hS ε A hIn c d e hz
  have hmem : z ∈ W := by
    exact ⟨(mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hR).mpr h.1)),
      (mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hR).mpr h.2))⟩
  calc
    _ ≤ ∑ j, ‖κ d j z‖ :=
      Finset.single_le_sum (f := fun j => ‖κ d j z‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ e)
    _ ≤ cost z :=
      Finset.single_le_sum (f := fun j => ∑ k, ‖κ j k z‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ d)
    _ ≤ ‖cost z‖ := le_abs_self _
    _ ≤ _ := (hM z hmem).trans (le_max_left _ _)

variable {C r B : ℝ} (hC : ∀ d e z, ‖κ d e z‖ ≤ C) (hr : 1 ≤ r) (hB : 0 ≤ B)

include hIn in
private theorem trialNonlinearSpinKernel_support (d : Spins (o+2)) (e : Spins (i+2))
    {z : Shell (o+2) × Shell (i+2)} (hz : κ d e z ≠ 0) :
    (∀ j, ‖z.1 j‖ ≤ R) ∧ ∀ j, ‖z.2 j‖ ≤ R :=
  trialNonlinearRowSupport hg hθm hθ'm hθ hθ' hS ε A hIn c d e hz

/-- Compress the exact polarized coefficient on both physical
occupations and sum every unchanged count. -/
def trialLocalizedNonlinearFockSeries (F : Fock H hbar) (hV : MeasurableSet V)
    (hg : Measurable g) (hθm : Measurable θ) (hθ'm : Measurable θ')
    (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')
    (ε : Fin n → Bool) (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => TrialColumnSpace) ℂ)
    (hgi : Integrable g) (hθc : Continuous θ) (hD : IsCompact D) (hSupp : Function.support θ' ⊆ D)
    (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R) (c : Constants)
    (hC : ∀ d e z, ‖trialNonlinearSpinKernel hg hθm hθ'm hθ hθ' hS ε A c d e z‖ ≤ C) (hr : 1 ≤ r) (hB : 0 ≤ B) (t : ℝ) : Op H :=
  trialCartesianFockSeries F hV c (m := Fintype.card (TrialNegativeSlots ε)) (n := Fintype.card (TrialPositiveSlots ε))
    (K := trialNonlinearSpinKernel hg hθm hθ'm hθ hθ' hS ε A c) hR
    (fun d e => (trialNonlinearSpinKernel_continuous hg hθm hθ'm hθ hθ' hS ε A hgi hθc hD hSupp c d e).measurable)
    hC (trialNonlinearSpinKernel_support hg hθm hθ'm hθ hθ' hS ε A hIn c) hr hB t

end QG.Scalar.Scattering
