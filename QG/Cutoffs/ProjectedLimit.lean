import QG.Cutoffs.ImageLimit
import QG.Cutoffs.OrderDerivative

/-! Fixed-span conclusions in number graphs. All shapes are allowed. The permanent
reference is the one carried from the first visit. -/

noncomputable section
open Filter InnerProductSpace NormedSpace
open scoped Topology
namespace QG.Cutoffs.RadialData
open ScalarModel Construction Oscillator

variable {c : Constants} {p : Plan c} {n : ℕ}
    (I : RadialData p) (a : Site) (k : ℕ)

theorem normalized :
    let P := fun l => groundProjection (I.regulator.law a l).dyn (I.visits.ref a)
    let T := numberPower I.regulator a k
    let l := degreeTail a p.series
    P none ≠ 0 ∧ ∃ y : ℕ × Wall → (p.H a).E, ∃ y₀,
      (∀ᶠ m in l, P (some m) ≠ 0 ∧ Graph T (normalize (P (some m))) (y m)) ∧
      Graph T (normalize (P none)) y₀ ∧
      Tendsto (fun m => (normalize (P (some m)),y m)) l (𝓝 (normalize (P none),y₀)) := by
  let z : Sample 0 := (fun i => Fin.elim0 i, 0)
  obtain ⟨ht,_,hv⟩ := I.limits a
  have he := I.trials.phase a ht.projectionNe
  have hg := I.graph a k [] z
  rw [(I.atSite a).1.start,he] at hg
  have hy := (I.imageLimit a k [] isCompact_singleton).2.tendsto_at (Set.mem_singleton z)
  refine ⟨ht.projectionNe,_,_,?_,hg,Tendsto.prodMk_nhds ?_ hy⟩
  · filter_upwards [I.finiteGraphs a k,I.finiteRuns.eventual a,I.trials.tail a] with m hm hr hf
    have h := hm 0 [] z
    rw [hr.start,hf.2 hf.1.projectionNe] at h
    exact ⟨hf.1.projectionNe,h⟩
  · unfold GroundAt at hv
    rw [he] at hv
    exact Tendsto.congr' ((I.trials.tail a).mono fun _ h => h.2 h.1.projectionNe) hv

theorem projected (w : Pattern n) (d : List (Fin n)) {K : Set (Sample n)} (hK : IsCompact K) :
    let T := numberPower I.regulator a k
    let l := degreeTail a p.series
    let D := fun m => (I.regulator.law a (some m)).dyn
    let A := (I.regulator.law a none).dyn
    let L := derivatives c.hbar w d
    let W := fun m z => rankOne ℂ (combine (I.visits.images k a m) L z) (D m).S.vacuum
    let V := fun z => rankOne ℂ (combine (I.images a k) L z) A.S.vacuum
    (∀ᶠ m in l, ∀ z, Projected (D m) T w d z (W m z)) ∧
    (∀ z, Projected A T w d z (V z)) ∧ TendstoUniformlyOn W V l K := by
  obtain ⟨hc,hu⟩ := I.terms a k (derivatives c.hbar w d) hK
  refine ⟨?_,?_,uniformRank hK hc hu (I.limits a).2.2 (fun _ => vacuumNorm _)⟩
  · filter_upwards [I.finiteGraphs a k,I.finiteRuns.eventual a,I.trials.tail a] with m hm hr hf z
    exact projectedLine hf.1.simple (hr.mixed (oscillatorHalfStep _) w d z)
      (combineImages _ _ fun u => hm n u z)
  · intro z
    exact projectedLine (I.site a).1 ((I.atSite a).1.mixed (oscillatorHalfStep _) w d z)
      (combineImages _ _ fun u => I.graph a k u z)

variable (i : Fin n) (w : Pattern n) (d : List (Fin n)) (z : Sample n) (s : ℝ)

theorem imageDerivative :
    HasDerivAt (fun u => combine (I.images a k) (derivatives c.hbar w d) (along z i u))
      (combine (I.images a k) (derivatives c.hbar w (i::d)) (along z i s)) s :=
  (I.atSite a).1.graphDerivative (oscillatorHalfStep _) (numberOp_closed _ _ _)
    (I.graph a k) (fun v _ hK => (I.imageLimit a k v hK).1) i _ z s

theorem projectedDerivative :
    let x := (I.regulator.law a none).dyn.S.vacuum
    HasDerivAt (fun u => rankOne ℂ (combine (I.images a k) (derivatives c.hbar w d)
        (along z i u)) x)
      (rankOne ℂ (combine (I.images a k) (derivatives c.hbar w (i::d)) (along z i s)) x) s :=
  rankDerivative (I.imageDerivative a k i w d z s) _

end QG.Cutoffs.RadialData
