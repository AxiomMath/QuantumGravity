import QG.Scalar.Fields.Newton.Activation.NewtonGramPair

/-! The zero-time scalar of the actual guarded Taylor list. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Scattering
open private trialPairedTaylorFockTerm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorWickSum

set_option autoImplicit false
set_option maxRecDepth 8192

variable (c : Constants) {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθc : Continuous θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1)
    (hgi : Integrable g) {D : Set Space3} (hD : IsCompact D)
    (hSupp : Function.support θ' ⊆ D) {R : ℝ} (hR : 0 ≤ R)
    (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)

local notation "hc" => hθc.measurable
local notation "hS" => HasCompactSupport.of_support_subset_isCompact hD hSupp

local notation "val" => newtonTaylorPair c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn

/-- The bias guard appears once, outside the polarization sum. -/
def newtonTaylorList {β : ℝ} (hβ : 0 ≤ β) (ps : List TrialRealTaylorTerm)
    (f : {f : Amp // Amplitude f}) : ℂ :=
  newtonGramPair c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn
    (w := fun _ => β) measurable_const (M := β) (fun _ => (abs_of_nonneg hβ).le) f +
    (ps.map fun p => (p.polarization.map fun e => val e.1 e.2 f).sum).sum

private theorem trial_columns {j : ℕ} {a : ℝ}
    (T : ∀ {n : ℕ}, (Fin n → Bool) → TrialTaylorForm n → ∀ x : Realized c, ∀ r : ℝ, 1 ≤ r → Op x.H)
    (t : ∀ {n : ℕ}, (Fin n → Bool) → TrialTaylorForm n → {f : Amp // Amplitude f} → ℂ)
    (h : ∀ {n : ℕ} (ε : Fin n → Bool) (A : TrialTaylorForm n), NewtonWickColumn c j a (T ε A) (t ε A))
    (ps : List TrialRealTaylorTerm) :
    NewtonWickColumn c j a
      (fun x r hr => (ps.flatMap fun p => p.polarization.map fun e => T e.1 e.2 x r hr).sum)
      (fun f => (ps.map fun p => (p.polarization.map fun e => t e.1 e.2 f).sum).sum) := by
  induction ps with
  | nil =>
    refine ⟨0,le_rfl,fun _ _ _ => by simp,fun _ _ _ => ⟨by simp,?_⟩⟩
    intros
    simp
  | cons p ps ih =>
    have hp := NewtonWickColumn.sum (c := c) (j := j) (a := a) p.polarization
      (fun e => T e.1 e.2) (fun e => t e.1 e.2) (fun e _ => h e.1 e.2)
    simp only [List.flatMap_cons,List.map_cons,List.sum_append,List.sum_cons]
    exact hp.add ih

variable (j : ℕ) (hV : ∀ k, θ k ≠ 0 → k ∈ trialPhysicalAnnulus c j 1)
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hSupport : ∀ y, B < y → trialAnnularEnergyWindow j a y = 0)

local notation "ann" => trialPhysicalAnnulus_measurable c j 1
local notation "window" => trialAnnularEnergyWindow j a

set_option maxHeartbeats 700000 in
include hV ha hSupport in
/-- Control the complete uncut sum at all radii. The price is independent
of the realization, radius and incident Fock column. -/
theorem newton_taylor_list {β : ℝ} (hβ : 0 ≤ β) (ps : List TrialRealTaylorTerm) :
    NewtonWickColumn c j a
      (fun x _ hr => trialRealTaylorWickSum x ann hg hc hθ'm hθ hθ' hS hgi hθc
        hD hSupp hR hIn hr hB window β ps)
      (newtonTaylorList c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn hβ ps) := by
  have hList := trial_columns c (j := j) (a := a)
    (fun {_} ε A x _ hr => trialPairedTaylorFockTerm x ann hg hc hθ'm hθ hθ' hS hgi hθc
      hD hSupp hR hIn hr hB window ε A)
    (fun {_} ε A => val ε A)
    (fun ε A => newton_taylor_pair c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn ε A j hV ha hB hSupport) ps
  exact (newton_guard_pair c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn j hV ha hB hSupport hβ).add hList

end QG.Scalar.Fields
