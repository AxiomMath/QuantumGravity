import QG.Cutoffs.ArrivalLimits
import QG.Cutoffs.BandMatch
import QG.Cutoffs.DemandLimit
import QG.Cutoffs.ReferenceLevels

/-! One level per setting suffices. Both directions keep the site
placement fixed, on the original two independent count tails.
The selector may also choose infinity. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Construction QG.Approximation

variable {c : Constants} {P : WeightedAxes} {L : Bands} {t : Counts → Demand}
    {m : ℕ → ℕ} (b : TestedSeries c P L t m) {g s : ℕ}
    {u v : Setting g s b.series.threshold → Level}

/-- The empty word tests the oriented vacuum at every admissible
level against the same fixed band vector. -/
theorem groundDistance (ht : Tendsto (fun A => (t A).ε) countTail (𝓝 0))
    (hu : ∀ i, allowedAt b.series.threshold (site i) (u i))
    (hv : ∀ i, allowedAt b.series.threshold (site i) (v i)) :
    Tendsto (fun i => dist (b.data.regulator.law (site i) (u i)).dyn.S.vacuum
      (b.data.regulator.law (site i) (v i)).dyn.S.vacuum)
      (Setting.removal g s b.series.threshold) (𝓝 0) := by
  have hε := (ht.const_mul 2).comp (countsLimit (bg := g) (bs := s) (J := b.series.threshold))
  rw [mul_zero] at hε
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hε
  filter_upwards [assignedEventually] with i ha
  have h := (twoLevels b ha (hu i) (hv i)).products
  obtain ⟨x,y,hx,hy,hb⟩ := h.ground (P.basis (site i)) [] (Nat.zero_le _)
    (by simp [Oscillator.BoundedProduct])
  change (b.data.regulator.law (site i) (u i)).dyn.S.vacuum = x at hx
  change (b.data.regulator.law (site i) (v i)).dyn.S.vacuum = y at hy
  erw [dist_eq_norm,hx,hy]
  exact hb.norm

variable {H : Hilbert} {U : SitePlacement H} {Z : Values H} (ht : Exhausts t)

include ht

theorem referenceLevel_iff (hu : ∀ i, allowedAt b.series.threshold (site i) (u i)) :
    RawLimit (F := fun i => siteSpace (site i)) (Setting.removal g s b.series.threshold)
      (fun i => U (site i)) (fun i => bandColumns c P L (site i)) Z ↔
    RawLimit (F := fun i => siteSpace (site i)) (Setting.removal g s b.series.threshold)
      (fun i => U (site i)) (fun i => (testedData b).atLevel (site i) (u i)) Z := by
  symm
  apply rawLimit_iff_of_close
  intro n w K hK ε hε
  filter_upwards [ht.covers c.hbar w hK hε] with i hi z hz
  exact (levelWord b hi.1 (hu i) hi.2.2.1 (hi.2.2.2 z hz)).trans_lt hi.2.1

theorem matchSelected (S : ∀ g s, Setting g s b.series.threshold → Level)
    (hs : ∀ g s i, allowedAt b.series.threshold (site i) (S g s i)) :
    BandMatch c P L U Z ↔ ∀ g s, RawLimit (F := fun i => siteSpace (site i))
      (Setting.removal g s b.series.threshold) (fun i => U (site i))
        (fun i => (testedData b).atLevel (site i) (S g s i)) Z :=
  (bandMatch_iff b.series.threshold).trans
    (forall_congr' fun g => forall_congr' fun s => referenceLevel_iff b ht (hs g s))

theorem matchVisits :
    BandMatch c P L U Z ↔ ∀ g s, RawLimit (F := fun i => siteSpace (site i))
      (Setting.removal g s b.series.threshold) (fun i => U (site i))
        (fun i => b.visits.values (site i) (i.degree,i.wall)) Z :=
  matchSelected b ht (fun _ _ => actualLevel)
    (fun _ _ i => Or.inr ⟨i.degree,i.wall,i.even,i.later,rfl⟩)

/-- The bare law at the arrival degree already suffices. -/
theorem matchArrival :
    BandMatch c P L U Z ↔ ∀ g s, RawLimit (F := fun i => siteSpace (site i))
      (Setting.removal g s b.series.threshold) (fun i => U (site i))
        (fun i => b.before (site i) (b.degrees.J (counts (site i)).index)) Z :=
  (matchVisits b ht).trans (forall_congr' fun _ => forall_congr' fun _ => bareLevel b)

variable {C : Continuum c.hbar} {V : SitePlacement C.H} {Y : Values C.H}

def fromBand (hz : Runs C.D Y) (h : BandMatch c P L V Y) : Construction.Approximation c C :=
  (testedData b).fromLimit (U := V) hz ((matchVisits b ht).mp h)

end QG.Cutoffs
