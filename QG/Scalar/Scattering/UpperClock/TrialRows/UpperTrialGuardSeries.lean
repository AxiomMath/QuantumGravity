import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialGuardAdjoint
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegRow

/-! The three-in, three-out localized guard, summed over every inactive
occupation with one bound on the unchanged active count. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open private guardEntries_measurable guardEntries_bound guardEntries_support from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialGuardAdjoint

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
variable {V : Set Space3} (hV : MeasurableSet V)
variable (c : Constants) (β : ℝ) {g θ θ' : Space3 → ℝ} {D : Set Space3} {R : ℝ}
    (hg : Measurable g) (hθm : Measurable θ) (hθ'm : Measurable θ') (hD : IsCompact D)
    (hSupp : Function.support θ' ⊆ D) (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
variable {r B : ℝ} (hr : 1 ≤ r) (hB : 0 ≤ B)

private def trialGuardSpectatorEnergy {s d : ℕ} (z : ((Shell d × Spins d) × Shell s) × Spins s) : ℝ :=
  (∑ j, ‖z.1.1.1 j‖) + ∑ j, ‖z.1.2 j‖

private theorem trialGuardSpectatorEnergy_measurable (s d : ℕ) :
    Measurable (trialGuardSpectatorEnergy (s := s) (d := d)) := by
  apply Measurable.add
  · exact Finset.measurable_sum _ fun j _ =>
      ((measurable_pi_apply j).comp measurable_fst.fst.fst).norm
  · exact Finset.measurable_sum _ fun j _ =>
      ((measurable_pi_apply j).comp measurable_fst.snd).norm

local notation "τ[" s "," d "]" => trialChangedLegSpectators (trialAnnularSpectators V d) s
local notation "hE[" s "," d "]" => trialGuardSpectatorEnergy_measurable s d

/-- The Cartesian guard row price is independent of both unchanged
occupations. -/
def trialGuardSeriesPrice : ℝ :=
  Real.sqrt (Fintype.card (Spins 3)) *
    (Fintype.card (Spins 3) * Real.sqrt (spatialTrialRowPrice 2 1 R (trialGuardUniformCost c β g D R)))

local notation "cost" => trialGuardSeriesPrice (g := g) (D := D) (R := R) c β
local notation "guard[" s "," d "]" => trialLocalizedGuardSpinRow c β hg hθm hθ'm hD hSupp hθ hθ' hR hIn τ[s,d] hE[s,d]

private def trialGuardAnnularRow (t : ℝ) (s d : ℕ) :
    TrialAnnularLabels V (s+3) d →L[ℂ]
      TrialAnnularLabels V (s+3) d :=
  trialAnnularChangedLegRow s d 3 3 hV (guard[s,d] t)

private theorem trialGuardAnnularRow_bound (t : ℝ) (s d : ℕ) :
    ‖trialGuardAnnularRow hV c β hg hθm hθ'm hD hSupp hθ hθ' hR hIn t s d‖ ≤ cost :=
  (trialAnnularChangedLegRow_norm_le s d 3 3 hV (guard[s,d] t)).trans
    (spatialTrialActiveSpinRow_norm_le c τ[s,d] hE[s,d] hR
      (guardEntries_measurable c β hg hθm hθ'm)
      (guardEntries_bound c β hD hSupp hθ hθ' hR hIn)
      (guardEntries_support c β hIn) t)

private theorem trialGuardSeriesPrice_nonneg : 0 ≤ cost := by
  unfold trialGuardSeriesPrice
  positivity

local notation "row" => trialGuardAnnularRow hV c β hg hθm hθ'm hD hSupp hθ hθ' hR hIn
local notation "price" => trialGuardAnnularRow_bound hV c β hg hθm hθ'm hD hSupp hθ hθ' hR hIn
local notation "hCost" => trialGuardSeriesPrice_nonneg (g := g) (D := D) (R := R) c β

/-- Sum the physical guard on the orthogonal annular count sectors. -/
def trialGuardFockSeries (t : ℝ) : Op H :=
  trialAnnularSeries F hV 3 3 hr hB hCost (row t) (price t)

theorem trialGuardFockSeries_norm_le (t : ℝ) :
    ‖trialGuardFockSeries F hV c β hg hθm hθ'm hD hSupp hθ hθ' hR hIn hr hB t‖ ≤
      trialAnnularRowPrice B 3 3 cost :=
  trialAnnularSeries_norm_le F hV 3 3 hr hB hCost (row t) (price t)

theorem trialGuardFockSeries_selfAdjoint :
    IsSelfAdjoint (trialGuardFockSeries F hV c β hg hθm hθ'm hD hSupp hθ hθ' hR hIn hr hB 0) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
  apply trialAnnularSeries_adjoint F hV 3 3 hr hB hCost (row 0) (price 0)
  intro s d
  rw [trialGuardAnnularRow, trialAnnularChangedLegRow_adjoint,
    (trialLocalizedGuardSpinRow_selfAdjoint c β hg hθm hθ'm hD hSupp hθ hθ' hR hIn
      τ[s,d] hE[s,d]).adjoint_eq]

set_option maxRecDepth 4000 in
/-- Both signed free ends of the localized guard on the full Fock space. -/
theorem trialGuardFockSeries_tendsto (ϑ : Cutoff) (v : H.E) :
    Tendsto (fun t => trialGuardFockSeries F hV c β hg hθm hθ'm hD hSupp hθ hθ' hR hIn hr hB t v)
      (cocompact ℝ) (𝓝 0) := by
  apply trialAnnularSeries_tendsto F hV 3 3 hr hB hCost row price v
  intro s d u
  apply trialAnnularChangedLegRow_tendsto s d 3 3 hV (fun t => guard[s,d] t)
  intro w
  unfold trialLocalizedGuardSpinRow
  exact spatialTrialActiveSpinRow_tendsto c τ[s,d] hE[s,d] hR
    (guardEntries_measurable c β hg hθm hθ'm)
    (guardEntries_bound c β hD hSupp hθ hθ' hR hIn)
    (guardEntries_support c β hIn) ϑ w

end QG.Scalar.Scattering
