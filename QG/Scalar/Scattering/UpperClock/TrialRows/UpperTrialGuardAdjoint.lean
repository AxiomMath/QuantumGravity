import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpinAdjoint
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialGuardRow

/-! The localized guard is a symmetric three-in, three-out row on
the full spin-valued Cartesian space. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel
open private trialGuardSupport from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialGuardRow

variable (c : Constants) (β : ℝ) {g θ θ' : Space3 → ℝ} {D : Set Space3} {R : ℝ}
    (hg : Measurable g) (hθm : Measurable θ) (hθ'm : Measurable θ') (hD : IsCompact D)
    (hSupp : Function.support θ' ⊆ D) (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)

variable {S : Type*} [MeasurableSpace S] (τ : Measure S) [SFinite τ]
    {E : S → ℝ} (hE : Measurable E)

private def guardEntries (d e : Spins 3) (z : Shell 3 × Shell 3) : ℂ :=
  trialLocalizedGuardCoeff c β g θ θ' z.1 z.2 d e

include hg hθm hθ'm in
private theorem guardEntries_measurable (d e : Spins 3) :
    Measurable (guardEntries (g := g) (θ := θ) (θ' := θ') c β d e) :=
  trialLocalizedGuardCoeff_measurable c β hg hθm hθ'm d e

include hD hSupp hθ hθ' hR hIn in
private theorem guardEntries_bound (d e : Spins 3) (z : Shell 3 × Shell 3) :
    ‖guardEntries (g := g) (θ := θ) (θ' := θ') c β d e z‖ ≤ trialGuardUniformCost c β g D R :=
  trialLocalizedGuardCoeff_norm_le c β hD hSupp hθ hθ' hR hIn z.1 z.2 d e

include hIn in
private theorem guardEntries_support (d e : Spins 3) {z : Shell 3 × Shell 3}
    (hz : guardEntries (g := g) (θ := θ) (θ' := θ') c β d e z ≠ 0) :
    (∀ i, ‖z.1 i‖ ≤ R) ∧ ∀ i, ‖z.2 i‖ ≤ R :=
  trialGuardSupport c β hIn d e hz

private theorem guardEntries_reversed :
    trialReverseSpinKernel (guardEntries (g := g) (θ := θ) (θ' := θ') c β) =
      guardEntries (g := g) (θ := θ) (θ' := θ') c β := by
  funext d e z
  exact trialLocalizedGuardCoeff_conj c β g θ θ' z.2 z.1 e d

/-- The full guard row keeps all spectator labels and uses all Cartesian
polarizations on the three changed legs. -/
def trialLocalizedGuardSpinRow (t : ℝ) : TrialActiveSpinL2 τ 3 →L[ℂ] TrialActiveSpinL2 τ 3 :=
  spatialTrialActiveSpinRow c τ (m := 2) (n := 1) hE hR
    (guardEntries_measurable c β hg hθm hθ'm)
    (guardEntries_bound c β hD hSupp hθ hθ' hR hIn)
    (guardEntries_support c β hIn) t

/-- The Hermitian Gram density makes the zero-time guard self-adjoint on
every spectator measure. -/
theorem trialLocalizedGuardSpinRow_selfAdjoint :
    IsSelfAdjoint (trialLocalizedGuardSpinRow c β hg hθm hθ'm hD hSupp hθ hθ' hR hIn τ hE 0) := by
  let K := guardEntries (g := g) (θ := θ) (θ' := θ') c β
  have he : trialReverseSpinKernel K = K := guardEntries_reversed c β
  have aux (J : Spins 3 → Spins 3 → Shell 3 × Shell 3 → ℂ)
      (hm : ∀ d e, Measurable (J d e)) (hb : ∀ d e z, ‖J d e z‖ ≤ trialGuardUniformCost c β g D R)
      (hs : ∀ d e {z}, J d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ ∀ i, ‖z.2 i‖ ≤ R)
      (hJ : trialReverseSpinKernel K = J) :
      (trialLocalizedGuardSpinRow c β hg hθm hθ'm hD hSupp hθ hθ' hR hIn τ hE 0).adjoint =
        spatialTrialActiveSpinRow c τ hE hR hm hb hs 0 := by
    subst J
    exact spatialTrialActiveSpinRow_adjoint c τ hE hR (guardEntries_measurable c β hg hθm hθ'm)
      (guardEntries_bound c β hD hSupp hθ hθ' hR hIn) (guardEntries_support c β hIn) hm hb hs
  change (trialLocalizedGuardSpinRow c β hg hθm hθ'm hD hSupp hθ hθ' hR hIn τ hE 0).adjoint = _
  exact aux K (guardEntries_measurable c β hg hθm hθ'm)
    (guardEntries_bound c β hD hSupp hθ hθ' hR hIn) (guardEntries_support c β hIn) he

end QG.Scalar.Scattering
