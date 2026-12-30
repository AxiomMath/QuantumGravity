import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianCount
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageTaylor
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedGramEntries

/-! The supported tapered legs of the literal Taylor and guard rows
do not alter a count measured on the complementary leg region. -/

noncomputable section
open MeasureTheory Set QG.Recognition
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion Canonical.RadialDelay
open private guardEntries guardEntries_measurable guardEntries_bound guardEntries_support
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialGuardAdjoint
open private trialNonlinearSpinKernel trialNonlinearSpinKernel_continuous trialNonlinearSpinKernel_support
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearFockSeries
open private trialPairedTaylorFockTerm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorWickSum
open private trialReverseSpinKernel_measurable trialReverseSpinKernel_bound trialReverseSpinKernel_support
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPairedFock

variable {c : Constants} (x : Realized c) {U : Set Space3} (hU : MeasurableSet U) (I : Set ℕ)
variable {V : Set Space3} (hV : MeasurableSet V)

section Paired

variable {m n : ℕ} {R C : ℝ}
variable {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
variable (hR : 0 ≤ R) (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
variable {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1)

include hf in
private theorem trialPairedWindowedFockRow_legCount
    (hChanged : ∀ d e {z}, K d e z ≠ 0 → (∀ i, z.1 i ∉ U) ∧ (∀ i, z.2 i ∉ U)) :
    Commute (trialPairedWindowedFockRow x hV hR hmK hC hK hr hL f)
      (shellLegCountProjection x hU I) := by
  unfold trialPairedWindowedFockRow
  apply Commute.add_left
  · exact trialWindowedCartesianFockSeries_legCount x hU I hV hR hmK hC hK hr hL f hf 0 hChanged
  · apply trialWindowedCartesianFockSeries_legCount x hU I hV hR _ _ _ hr hL f hf 0
    intro d e z hz
    have h := hChanged e d (z := (z.2,z.1)) fun he => hz (by simp [trialReverseSpinKernel, trialReverseKernel, he])
    exact ⟨h.2,h.1⟩

end Paired

variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1)
variable {D : Set Space3} (hD : IsCompact D) (hSupp : Function.support θ' ⊆ D)
variable {R : ℝ} (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
variable {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1)
variable (hTiny : ∀ k ∈ U, θ k = 0)

include hTiny in
private theorem trialGuardFockSeries_legCount (β t : ℝ) :
    Commute (trialGuardFockSeries x.F hV c β hg hθm hθ'm hD hSupp hθ hθ' hR hIn hr hL t)
      (shellLegCountProjection x hU I) := by
  refine trialCartesianFockSeries_legCount x hU I hV (m := 1) (n := 1) hR
    (guardEntries_measurable c β hg hθm hθ'm)
    (guardEntries_bound c β hD hSupp hθ hθ' hR hIn)
    (guardEntries_support c β hIn) hr hL t ?_
  intro d e z hz
  have hs := trialLocalizedGuardCoeff_support c β g θ θ' z.1 z.2 d e hz
  exact ⟨fun i h => hs.1 i (hTiny _ h), fun i h => hs.2 i (hTiny _ h)⟩

include hf hTiny in
/-- Every polarized term in the installed finite Taylor list and its
six-leg guard preserve the exact count in the excluded region. -/
theorem trialRealTaylorWickSum_legCount (hS : HasCompactSupport θ')
    (hgi : Integrable g) (hθc : Continuous θ) (β : ℝ) (ps : List TrialRealTaylorTerm) :
    Commute (trialRealTaylorWickSum x hV hg hθm hθ'm hθ hθ' hS hgi hθc
      hD hSupp hR hIn hr hL f β ps) (shellLegCountProjection x hU I) := by
  unfold trialRealTaylorWickSum
  apply Commute.add_left
  · have hW := trialAnnularCountWindow_legCount x hU I hV (r := r) f hf
    exact (hW.mul_left (trialGuardFockSeries_legCount x hU I hV hg hθm hθ'm
      hθ hθ' hD hSupp hR hIn hr hL hTiny β 0)).mul_left hW
  · let P := shellLegCountProjection x hU I
    have hList (ls : List (Op x.H)) (hs : ∀ T ∈ ls, Commute T P) : Commute ls.sum P := by
      induction ls with
      | nil => exact Commute.zero_left P
      | cons t ts ih =>
        exact (hs t List.mem_cons_self).add_left (ih fun U hU => hs U (List.mem_cons_of_mem t hU))
    apply hList
    intro T hT
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hT
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
    unfold trialPairedTaylorFockTerm
    apply trialPairedWindowedFockRow_legCount x hU I hV hR _ _ _ hr hL f hf
    intro d e z hz
    have hs := trialLocalizedNonlinearCoeff_support hg hθm hθ'm hθ hθ' hS a.1 a.2 c d e z.1 z.2 hz
    exact ⟨fun i h => hs.1 i (hTiny _ h), fun i h => hs.2 i (hTiny _ h)⟩

end QG.Scalar.Scattering
