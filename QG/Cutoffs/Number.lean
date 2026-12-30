import QG.Cutoffs.ProjectionWords
import QG.Cutoffs.Comparison
import QG.Oscillator.NumberScale

/-! In every number order use the same vacuum and the actual shifted energy. Only finite
images are tested. -/

noncomputable section
open Filter InnerProductSpace NormedSpace
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Oscillator

variable {c : Constants} {r : Regulator c}
    {n k : ℕ}

abbrev numberPower (r : Regulator c) (a : Site) (k : ℕ) :=
  numberOp c.quantum (r.coordinates a) k

structure NumberTests (E : FixedTests r) (k : ℕ) where
  images : FiniteValues r
  blocks : BlockTests r E.schedule images
  graph : ∀ a, ∀ᶠ m in degreeTail a r.series, ∀ j w z,
    Graph (numberPower r a k) (E.finite a m j w z) (images a m j w z)
  regular : ∀ a, ∀ᶠ m in degreeTail a r.series, ∀ j w K, IsCompact K →
    ContinuousOn (images a m j w) K

namespace NumberTests

variable {E : FixedTests r} (G : NumberTests E k)

theorem continuous {K : Set (Sample n)} (hK : IsCompact K) (a : Site) (L : Terms n) :
    ContinuousOn (combine (G.blocks.limit a) L) K := by
  let _ := degreeNonempty a r.series
  induction L with
  | nil => exact continuousOn_const
  | cons b l ih =>
    rcases b with ⟨q,w⟩
    rw [show combine (G.blocks.limit a) ((q,w) :: l) =
      fun z => q • G.blocks.limit a n w z + combine (G.blocks.limit a) l z from
        funext (combineCons _ _ _ _)]
    have h := (G.blocks.raw a n w K hK).continuousOn
      ((G.regular a).frequently.mono fun m hm => hm n w K hK)
    exact (continuousOn_const.smul h).add ih

/-- The projected word, differentiated in the original slots, converges
in operator norm after applying the maximal number power. -/
theorem projected (law : ∀ a, InfiniteLaw r a) (a : Site)
    (w : Pattern n) (d : List (Fin n)) (K : Set (Sample n)) (hK : IsCompact K) :
    let T := numberPower r a k
    let l := degreeTail a r.series
    let D := fun m => (r.law a (some m)).dyn
    let A := (r.law a none).dyn
    let L := derivatives c.hbar w d
    let W := fun m z => rankOne ℂ (combine (G.images a m) L z) (D m).S.vacuum
    let V := fun z => rankOne ℂ (combine (G.blocks.limit a) L z) A.S.vacuum
    (∀ᶠ m in l, ∀ z, Projected (D m) T w d z (W m z)) ∧
    (∀ z, Projected A T w d z (V z)) ∧ TendstoUniformlyOn W V l K := by
  obtain ⟨hf,hi,_,hu⟩ := E.blocks.output G.blocks a (numberOp_closed _ _ k)
    (G.graph a) w d K hK
  obtain ⟨hs,hlim,hr,_⟩ := E.atSite law a
  refine ⟨?_, fun z => projectedLine hs (hr.mixed (oscillatorHalfStep _) w d z) (hi z), ?_⟩
  · filter_upwards [E.trials.tail a, E.runs.eventual a, hf] with m ht hn hg z
    exact projectedLine ht.1.simple (hn.mixed (oscillatorHalfStep _) w d z) (hg z)
  · exact uniformRank hK (G.continuous hK a _) hu (fixedGround a hlim) fun _ => vacuumNorm _

include G in
/-- At the empty word the graph limits are exactly the normalized
projections of the permanent trial. This holds even outside Iₐ. -/
theorem normalized (law : ∀ a, InfiniteLaw r a) (a : Site) :
    let P := fun l => groundProjection (r.law a l).dyn (E.trials.ref a)
    let T := numberPower r a k
    let l := degreeTail a r.series
    P none ≠ 0 ∧ ∃ y : ℕ × Wall → (r.H a).E, ∃ y₀,
      (∀ᶠ m in l, P (some m) ≠ 0 ∧ Graph T (normalize (P (some m))) (y m)) ∧
      Graph T (normalize (P none)) y₀ ∧
      Tendsto (fun m => (normalize (P (some m)),y m)) l (𝓝 (normalize (P none),y₀)) := by
  let _ := degreeNonempty a r.series
  let z : Sample 0 := (fun i => Fin.elim0 i, 0)
  obtain ⟨_,hs⟩ := (law a).1
  obtain ⟨hr,hc⟩ := rawOfEntire hs
  obtain ⟨ht,_,ho⟩ := E.trials.limits a hr hc
  have he := E.trials.phase a ht.projectionNe
  have hv : Tendsto (fun m => normalize
      (groundProjection (r.law a (some m)).dyn (E.trials.ref a))) (degreeTail a r.series)
      (𝓝 (normalize (groundProjection (r.law a none).dyn (E.trials.ref a)))) := by
    rw [← he]
    exact Tendsto.congr' ((E.trials.tail a).mono fun _ h => h.2 h.1.projectionNe) ho
  have hy := G.blocks.tendsto a [] z
  have hg := (G.graph a).and ((E.runs.eventual a).and (E.trials.tail a))
  refine ⟨ht.projectionNe, _, _, ?_, ?_, hv.prodMk_nhds hy⟩
  · filter_upwards [hg] with m hm
    have h := hm.1 0 [] z
    rw [hm.2.1.start, hm.2.2.2 hm.2.2.1.projectionNe] at h
    exact ⟨hm.2.2.1.projectionNe, h⟩
  · refine fixedGraphLimit (numberOp_closed _ _ _) ?_ hv hy
    filter_upwards [hg] with m hm
    have h := hm.1 0 [] z
    rwa [hm.2.1.start, hm.2.2.2 hm.2.2.1.projectionNe] at h

end NumberTests
end QG.Cutoffs
