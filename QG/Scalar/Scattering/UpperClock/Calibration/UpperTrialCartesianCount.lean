import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegDecision
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockMomentum
import QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection

/-! Changing only legs outside a measured momentum region preserves the
number of legs inside that region through the full annular Wick sum. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion
open private trialCartesianAnnularRow trialCartesianAnnularRow_bound trialUnchangedEnergy_measurable
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockSeries

private def shellLegCount (U : Set Space3) {n : ℕ} (k : Shell n) : ℕ :=
  (Finset.univ.filter fun i => k i ∈ U).card

private theorem shellLegCount_measurable {U : Set Space3} (hU : MeasurableSet U) (n : ℕ) :
    Measurable (shellLegCount U (n := n)) := by
  unfold shellLegCount
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.measurable_sum _ fun i _ => measurable_const.ite (measurable_pi_apply i hU)
    measurable_const

private theorem shellLegCount_perm (U : Set Space3) {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    shellLegCount U (k ∘ σ) = shellLegCount U k := by
  simp only [shellLegCount, Finset.card_eq_sum_ones, Finset.sum_filter, Function.comp_apply]
  exact Equiv.sum_comp σ fun i => if k i ∈ U then 1 else (0 : ℕ)

private theorem shellLegCount_append (U : Set Space3) {m n : ℕ} (k : Shell m) (l : Shell n) :
    shellLegCount U (Fin.append k l) = shellLegCount U k + shellLegCount U l := by
  simp only [shellLegCount, Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right]

private theorem shellLegCount_eq_zero (U : Set Space3) {n : ℕ} (k : Shell n)
    (h : ∀ i, k i ∉ U) : shellLegCount U k = 0 := by
  simp only [shellLegCount, Finset.card_eq_sum_ones, Finset.sum_filter, h, ite_false, Finset.sum_const_zero]

variable {c : Constants} (x : Realized c) {U : Set Space3} (hU : MeasurableSet U) (I : Set ℕ)

private def shellLegCountEvent (U : Set Space3) (I : Set ℕ) (n : ℕ) :=
  shellLegCount U (n := n) ⁻¹' I

/-- The spectral cut for the number of legs in a measured momentum set. -/
def shellLegCountProjection : Op x.H :=
  shellSetProjection x (shellLegCountEvent U I)
    (fun n => shellLegCount_measurable hU n MeasurableSet.of_discrete)
    (fun _ σ k => by simp only [shellLegCountEvent, mem_preimage, shellLegCount_perm])

local notation "Q" => shellLegCountProjection x hU I

theorem shellLegCountProjection_projection : Canonical.CellFrame.IsProjection Q :=
  shellSetProjection_projection x _ _ _

theorem shellLegCountProjection_wave (n : ℕ) (v : x.H.E) :
    x.F.wave n (Q v) =ᵐ[volume] fun k =>
      if shellLegCount U k ∈ I then x.F.wave n v k else 0 :=
  shellSetProjection_wave x _ _ _ n v

theorem shellLegCountProjection_charge {B : Set Four} (hB : MeasurableSet B) :
    Commute Q (x.F.charge.P B) :=
  shellSetProjection_charge x _ _ _ hB

variable {V : Set Space3} (hV : MeasurableSet V)
variable {m n : ℕ} {R C : ℝ}
variable {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
variable (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
variable {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L)

theorem trialCartesianFockSeries_legCount (t : ℝ)
    (hChanged : ∀ d e {z}, K d e z ≠ 0 → (∀ i, z.1 i ∉ U) ∧ (∀ i, z.2 i ∉ U)) :
    Commute (trialCartesianFockSeries x.F hV c hR hmK hC hK hr hL t) Q := by
  let T := trialCartesianAnnularRow hV c hR hmK hC hK t
  let hT := trialCartesianAnnularRow_bound hV c hR hmK hC hK t
  let hC₀ := trialCartesianSpinPrice_nonneg m n R C
  ext v : 1
  change trialAnnularSeries x.F hV (m+2) (n+2) hr hL hC₀ T hT (Q v) =
    Q (trialAnnularSeries x.F hV (m+2) (n+2) hr hL hC₀ T hT v)
  refine HasSum.unique (trialAnnularSeries_hasSum x.F hV (m+2) (n+2) hr hL hC₀ T hT (Q v)) ?_
  apply ((trialAnnularSeries_hasSum x.F hV (m+2) (n+2) hr hL hC₀ T hT v).mapL Q).congr_fun
  intro z
  by_cases hz : (z.1 : ℝ) ≤ L*r^2
  · simp only [trialAnnularCutSlice, ite_eq_left hz]
    refine DFunLike.congr_fun (trialAnnularCartesianSlice_shellDecision x hV hR hmK hC hK
      z.1 z.2 r (trialUnchangedEnergy_measurable z.1 z.2) t Q
      (shellLegCountProjection_projection x hU I).1 (shellLegCountEvent U I)
      (shellLegCountProjection_wave x hU I) ?_).eq v
    intro u v k l a b hk
    obtain ⟨h₁,h₂⟩ := hChanged a b hk
    simp only [shellLegCountEvent, mem_preimage, shellLegCount_append,
      shellLegCount_eq_zero U k h₁, shellLegCount_eq_zero U l h₂, add_zero]
  · simp only [trialAnnularCutSlice, ite_eq_right hz, zero_apply, map_zero]

variable (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1)

include hf in
theorem trialAnnularCountWindow_legCount :
    Commute (trialAnnularCountWindow x.F hV f r) Q := by
  ext v : 1
  apply wave_extensionality x.F
  intro j
  let W := trialAnnularCountWindow x.F hV f r
  filter_upwards [trialAnnularCountWindow_wave x.F hV f r hf j (Q v),
    trialAnnularCountWindow_wave x.F hV f r hf j v,
    shellLegCountProjection_wave x hU I j v, shellLegCountProjection_wave x hU I j (W v)]
    with z ha hb hc hd
  change x.F.wave j (W (Q v)) z = x.F.wave j (Q (W v)) z
  rw [ha, hd, hb, hc]
  split_ifs <;> simp

include hf in
theorem trialWindowedCartesianFockSeries_legCount (t : ℝ)
    (hChanged : ∀ d e {z}, K d e z ≠ 0 → (∀ i, z.1 i ∉ U) ∧ (∀ i, z.2 i ∉ U)) :
    Commute (trialWindowedCartesianFockSeries x hV hR hmK hC hK hr hL f t) Q :=
  ((trialAnnularCountWindow_legCount x hU I hV (r := r) f hf).mul_left
    (trialCartesianFockSeries_legCount x hU I hV hR hmK hC hK hr hL t hChanged)).mul_left
    (trialAnnularCountWindow_legCount x hU I hV (r := r) f hf)

end QG.Scalar.Scattering
