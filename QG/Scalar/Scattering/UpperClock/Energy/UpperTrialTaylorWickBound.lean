import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorWickSum

/-! Uniform bounds for the normalized Taylor operator as the divided
ladder scale varies. The constants do not involve the spectator count. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel
open private trialPairedTaylorFockTerm trialPairedTaylorDensity_bound
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorWickSum
open private trialGuardSeriesPrice_nonneg from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialGuardSeries

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')
    (hgi : Integrable g) (hθc : Continuous θ)
variable {D : Set Space3} (hD : IsCompact D) (hSupp : Function.support θ' ⊆ D)
variable {R : ℝ} (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
variable {L : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1)
variable (β : ℝ) (ps : List TrialRealTaylorTerm)

private def trialTaylorPairPrice {n : ℕ} (ε : Fin n → Bool) (A : TrialTaylorForm n) : ℝ :=
  let C := (trialPairedTaylorDensity_bound (c := c) hg hθm hθ'm hθ hθ' hS hgi hθc
    hD hSupp hR hIn ε A).choose
  let o := Fintype.card (TrialNegativeSlots ε)
  let i := Fintype.card (TrialPositiveSlots ε)
  2 * trialAnnularRowPrice L (o+2) (i+2) (trialCartesianSpinPrice o i R C)

include hf in
private theorem trialPairedTaylorFockTerm_bound {n : ℕ} (ε : Fin n → Bool) (A : TrialTaylorForm n)
    {r : ℝ} (hr : 1 ≤ r) :
    ‖trialPairedTaylorFockTerm x hV hg hθm hθ'm hθ hθ' hS hgi hθc
      hD hSupp hR hIn hr hL f ε A‖ ≤
    trialTaylorPairPrice (c := c) (L := L) hg hθm hθ'm hθ hθ' hS hgi hθc hD hSupp hR hIn ε A := by
  unfold trialPairedTaylorFockTerm trialTaylorPairPrice
  exact trialPairedWindowedFockRow_norm_le x hV hR _ _ _ hr hL f hf

include hf in
/-- A fixed normalized stage has one norm ceiling at every physical
dyadic radius. Count and energy cutoffs do not enlarge that ceiling. -/
theorem exists_trialRealTaylorWickSum_uniform_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℝ, ∀ hr : 1 ≤ r,
      ‖trialRealTaylorWickSum x hV hg hθm hθ'm hθ hθ' hS hgi hθc hD hSupp hR hIn
        hr hL f β ps‖ ≤ C := by
  let D₀ := trialAnnularRowPrice L 3 3 (trialGuardSeriesPrice (g := g) (D := D) (R := R) c β)
  let price {n : ℕ} (ε : Fin n → Bool) (A : TrialTaylorForm n) :=
    trialTaylorPairPrice (c := c) (L := L) hg hθm hθ'm hθ hθ' hS hgi hθc hD hSupp hR hIn ε A
  let costs := ps.flatMap fun p => p.polarization.map fun a => price a.1 a.2
  refine ⟨max 1 (D₀ + costs.sum), le_max_left _ _, fun r hr => le_trans ?_ (le_max_right _ _)⟩
  let W := trialAnnularCountWindow x.F hV f r
  let G := trialGuardFockSeries x.F hV c β hg hθm hθ'm hD hSupp hθ hθ' hR hIn hr hL 0
  have hW : ‖W‖ ≤ 1 := trialAnnularCountWindow_norm_le x.F hV f r hf
  have hG : ‖G‖ ≤ D₀ := trialGuardFockSeries_norm_le x.F hV c β hg hθm hθ'm hD hSupp hθ hθ' hR hIn hr hL 0
  have hGuard : ‖W * G * W‖ ≤ D₀ := by
    calc
      _ ≤ ‖W * G‖ * ‖W‖ := norm_mul_le _ _
      _ ≤ (‖W‖ * ‖G‖) * 1 := mul_le_mul (norm_mul_le _ _) hW (norm_nonneg _) (by positivity)
      _ ≤ _ := by rw [mul_one]; exact (mul_le_of_le_one_left (norm_nonneg _) hW).trans hG
  let T {n : ℕ} (ε : Fin n → Bool) (A : TrialTaylorForm n) :=
    trialPairedTaylorFockTerm x hV hg hθm hθ'm hθ hθ' hS hgi hθc hD hSupp hR hIn hr hL f ε A
  have hTerms (ts : List TrialRealTaylorTerm) :
      ‖(ts.flatMap fun p => p.polarization.map fun a => T a.1 a.2).sum‖ ≤
        (ts.flatMap fun p => p.polarization.map fun a => price a.1 a.2).sum := by
    induction ts with
    | nil => simp
    | cons p ts ih =>
        rw [List.flatMap_cons, List.flatMap_cons, List.sum_append, List.sum_append]
        have hp (ls : List ((Fin p.degree → Bool) × TrialTaylorForm p.degree)) :
            ‖(ls.map fun a => T a.1 a.2).sum‖ ≤ (ls.map fun a => price a.1 a.2).sum := by
          induction ls with
          | nil => simp
          | cons a ls ha =>
              simp only [List.map_cons, List.sum_cons]
              exact (norm_add_le _ _).trans (add_le_add
                (trialPairedTaylorFockTerm_bound x hV hg hθm hθ'm hθ hθ' hS hgi hθc
                  hD hSupp hR hIn hL f hf a.1 a.2 hr) ha)
        exact (norm_add_le _ _).trans (add_le_add (hp _) ih)
  unfold trialRealTaylorWickSum
  exact (norm_add_le _ _).trans (add_le_add hGuard (hTerms ps))

end QG.Scalar.Scattering
