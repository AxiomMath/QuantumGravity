import QG.Cutoffs.SiteTail
import QG.Cutoffs.ReferenceModel

/-! The placement test on the prescribed reference matrix precedes
the choice of the one geometric series. There is a single unitary
per site. It has no level, test or box argument. -/

noncomputable section
open Filter
namespace QG.Cutoffs
open ScalarModel QG.Approximation

abbrev siteSpace (a : Site) := oscillatorSpace (a.g+a.s)

abbrev SitePlacement (H : Hilbert) := ∀ a, Unitary (siteSpace a) H

def BandMatch (c : Constants) (P : WeightedAxes) (L : Bands) {H : Hilbert}
    (U : SitePlacement H) (Z : Values H) : Prop :=
  ∀ j, RawLimit (F := siteSpace) (siteTail j) U (bandColumns c P L) Z

variable {c : Constants} {P : WeightedAxes} {L : Bands}
    {H : Hilbert} {U : SitePlacement H} {Z : Values H}

theorem bandMatch_iff (J : ℕ → ℕ → ℕ) :
    BandMatch c P L U Z ↔ ∀ g s, RawLimit (F := fun i => siteSpace (site i))
      (Setting.removal g s J) (fun i => U (site i)) (fun i => bandColumns c P L (site i)) Z := by
  constructor
  · intro h g s n w K hK
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    exact sitesLimit.eventually (Metric.tendstoUniformlyOn_iff.mp (h _ n w K hK) ε hε)
  intro h j n w K hK
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  rw [← siteTail_eq J j,eventually_map]
  exact Metric.tendstoUniformlyOn_iff.mp (h j j n w K hK) ε hε

variable {ι : Type} {F : ι → Hilbert} {V : ∀ i, Unitary (F i) H} {f : Filter ι}
    {X Y : ∀ i, Values (F i)}

theorem RawLimit.of_close (h : RawLimit f V X Z)
    (d : ∀ n (w : Mixed n) K, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in f, ∀ z ∈ K, dist (X i n w z) (Y i n w z) < ε) :
    RawLimit f V Y Z := by
  intro n w K hK
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h n w K hK) _ (half_pos hε),
    d n w K hK _ (half_pos hε)] with i hi hd z hz
  refine (dist_triangle _ (V i (X i n w z)) _).trans_lt ?_
  rw [(V i).isometry.dist_eq]
  exact (add_lt_add (hi z hz) (hd z hz)).trans_eq (add_halves _)

theorem rawLimit_iff_of_close
    (d : ∀ n (w : Mixed n) K, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in f, ∀ z ∈ K, dist (X i n w z) (Y i n w z) < ε) :
    RawLimit f V X Z ↔ RawLimit f V Y Z := by
  refine ⟨fun h => h.of_close d,fun h => h.of_close ?_⟩
  intro n w K hK ε hε
  filter_upwards [d n w K hK ε hε] with i hi z hz
  rw [dist_comm]
  exact hi z hz

end QG.Cutoffs
