import QG.Cutoffs.BandMatch
import QG.Cutoffs.OriginalCharge

/-! The bare arrival and every eligible level agree in the count
limit. This includes an arbitrary selection depending on both box
bounds, both counts, both shapes, degree and wall. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel QG.Approximation Oscillator

variable {c : Constants} {L : Bands} {P : WeightedAxes} {t : Counts → Demand}
    {m : ℕ → ℕ} (b : TestedSeries c P L t m) {g s : ℕ} {n : ℕ} {K : Set (Sample n)}

/-- Uniform convergence to the arriving bare columns, before any
placement. The charge is uniform even in the allowed selector. -/
theorem arrivalClose (w : Mixed n) (hK : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in Setting.removal g s b.series.threshold, ∀ l,
      allowedAt b.series.threshold (site i) l → ∀ z ∈ K,
        dist ((testedData b).atLevel (site i) l n w z)
          (b.before (site i) (b.degrees.J (counts (site i)).index) n w z) < ε := by
  obtain ⟨k,hk⟩ := sampleBound c.hbar hK
  let v := largeTest (max w.length k)
  filter_upwards [coversOriginal g s b.series.threshold v he] with i hi l hl z hz
  have h := anchorCost b le_rfl hi.1 (atOriginal b hl)
  have hv := chargeRestrict h hi.2.1 le_rfl
  have hs : sampleSize c.hbar z ≤ v.R := (hk z hz).trans (Nat.cast_le.mpr (le_max_right ..))
  have he' := (dyadic_pos (counts (site i)).index).le
  rw [← (testedData b).computedAt hl]
  refine (hv.values (P.basis (site i)) (le_max_left ..) (sample_bounded _ hs w)).trans_lt ?_
  rw [dyadicHalf]
  exact (half_le_self he').trans_lt hi.2.2

theorem choicesClose (w : Mixed n) (hK : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in Setting.removal g s b.series.threshold, ∀ l l',
      allowedAt b.series.threshold (site i) l → allowedAt b.series.threshold (site i) l' →
      ∀ z ∈ K, dist ((testedData b).atLevel (site i) l n w z)
        ((testedData b).atLevel (site i) l' n w z) < ε := by
  filter_upwards [arrivalClose b w hK (half_pos he)] with i h l l' hl hl' z hz
  exact (dist_triangle_right ..).trans_lt
    ((add_lt_add (h _ hl z hz) (h _ hl' z hz)).trans_eq (add_halves _))

variable {H : Hilbert} {U : SitePlacement H} {Z : Values H}

theorem oneLevel (u : Setting g s b.series.threshold → Level)
    (hu : ∀ i, allowedAt b.series.threshold (site i) (u i)) :
    RawLimit (F := fun i => siteSpace (site i)) (Setting.removal g s b.series.threshold)
      (fun i => U (site i)) (fun i => (testedData b).atLevel (site i) (u i)) Z ↔
    RawLimit (F := fun i => siteSpace (site i)) (Setting.removal g s b.series.threshold)
      (fun i => U (site i)) (fun i => b.visits.values (site i) (i.degree,i.wall)) Z := by
  apply rawLimit_iff_of_close
  intro n w K hK ε he
  filter_upwards [choicesClose b w hK he] with i hi
  exact hi _ (actualLevel i) (hu i) (.inr ⟨_,_,i.even,i.later,rfl⟩)

theorem bareLevel :
    RawLimit (F := fun i => siteSpace (site i)) (Setting.removal g s b.series.threshold)
      (fun i => U (site i)) (fun i => b.visits.values (site i) (i.degree,i.wall)) Z ↔
    RawLimit (F := fun i => siteSpace (site i)) (Setting.removal g s b.series.threshold)
      (fun i => U (site i)) (fun i => b.before (site i) (b.degrees.J (counts (site i)).index)) Z := by
  apply rawLimit_iff_of_close
  intro n w K hK ε he
  filter_upwards [arrivalClose b w hK he] with i hi
  exact hi (actualLevel i) (.inr ⟨_,_,i.even,i.later,rfl⟩)

end QG.Cutoffs
