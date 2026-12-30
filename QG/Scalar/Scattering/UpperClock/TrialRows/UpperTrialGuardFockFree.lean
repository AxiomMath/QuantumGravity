import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialGuardSeries
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockWindow

/-! Test the three-in, three-out localized guard against the original
free Fock group while retaining both smooth count factors. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open private guardEntries guardEntries_measurable guardEntries_bound guardEntries_support
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialGuardAdjoint

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
variable (β : ℝ) {g θ θ' : Space3 → ℝ} {D : Set Space3} {R : ℝ}
variable (hg : Measurable g) (hθm : Measurable θ) (hθ'm : Measurable θ') (hD : IsCompact D)
variable (hSupp : Function.support θ' ⊆ D) (hθ : ∀ k, θ k ∈ Icc 0 1)
variable (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
variable {r B : ℝ} (hr : 1 ≤ r) (hB : 0 ≤ B)

local notation "G" =>
  trialGuardFockSeries x.F hV c β hg hθm hθ'm hD hSupp hθ hθ' hR hIn hr hB
local notation "hmK" => guardEntries_measurable c β hg hθm hθ'm
local notation "hC" => guardEntries_bound c β hD hSupp hθ hθ' hR hIn
local notation "hK" => guardEntries_support c β (g := g) (θ' := θ') hIn

theorem trialGuardFockSeries_apply_free (t : ℝ) (v : x.H.E) :
    G 0 (x.F.free t v) = G t v :=
  trialCartesianFockSeries_apply_free x hV (m := 1) (n := 1) hR hmK hC hK hr hB t v

theorem trialGuardFockSeries_decayOnFree (ϑ : Cutoff) (v : x.H.E) :
    Tendsto (fun t => G 0 (x.F.free t v)) (cocompact ℝ) (𝓝 0) :=
  (trialGuardFockSeries_tendsto x.F hV c β hg hθm hθ'm hD hSupp hθ hθ' hR hIn hr hB ϑ v).congr
    (fun t => (trialGuardFockSeries_apply_free x hV β hg hθm hθ'm hD hSupp hθ hθ' hR hIn hr hB t v).symm)

variable (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1)

include hf in
theorem trialWindowedGuardFockSeries_decayOnFree (ϑ : Cutoff) (v : x.H.E) :
    Tendsto (fun t => (trialAnnularCountWindow x.F hV f r * G 0 * trialAnnularCountWindow x.F hV f r)
      (x.F.free t v)) (cocompact ℝ) (𝓝 0) :=
  trialAnnularCountWindow_decayOnFree x.F hV f r hf (G 0)
    (trialGuardFockSeries_decayOnFree x hV β hg hθm hθ'm hD hSupp hθ hθ' hR hIn hr hB ϑ) v

end QG.Scalar.Scattering
