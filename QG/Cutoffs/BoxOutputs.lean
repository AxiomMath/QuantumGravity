import QG.Cutoffs.BoxFinite

/-! Oriented column comparisons in `sp:I:ct:action`. The graph test uses the true power of
1+N on the original oscillator. -/

noncomputable section
open Filter InnerProductSpace
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Construction Oscillator

variable {c : Constants} {p : Plan c} {r : Regulator c}
    {g s j n k : ℕ} {K : Set (Sample n)}

theorem NumberTests.limitGraph {E : FixedTests r} (G : NumberTests E k)
    (a : Site) (L : Terms n) (z : Sample n) :
    Graph (numberPower r a k) (combine (E.blocks.limit a) L z) (combine (G.blocks.limit a) L z) := by
  let _ := degreeNonempty a r.series
  exact combineImages _ _ fun w => fixedGraphLimit (numberOp_closed _ _ _)
    ((G.graph a).mono fun _ h => h n w z) (E.blocks.tendsto a w z) (G.blocks.tendsto a w z)

variable {X Y : FiniteValues r} {V W : LimitValues r}

theorem BoxComparison.vacuumOnBox (B₀ : BoxComparison r X V) (hx : FiniteRuns r X)
    (hv : ∀ a, Runs (r.law a none).dyn (V a)) (hj : 1 ≤ j) {Z : Type} (B : Set Z) :
    Tendsto (fun i => dist (r.law i.a none).dyn.S.vacuum
      (r.law i.a (some i.m)).dyn.S.vacuum) (boxTail g s j B) (𝓝 0) := by
  let z : Sample 0 := (fun i => Fin.elim0 i,0)
  refine (boxTendsto fun _ => dist_nonneg).mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := B₀ g s j hj 0 [] {z} isCompact_singleton hε
  refine ⟨max N (r.series.threshold g s),fun a hg hs ha d hd he t _ _ => ?_⟩
  subst g s
  obtain ⟨hd,ht⟩ := max_le_iff.mp hd
  have h := hN a rfl rfl ha d hd he t z rfl
  rw [(hv a).start,(hx a d he ht t).start] at h
  exact h

/-- Comparison in a fixed number graph including the actual words
before taking the graph images. -/
structure BoxGraphs (r : Regulator c) (k : ℕ) (X Y : FiniteValues r) (V W : LimitValues r) : Prop where
  finite : FiniteRuns r X
  entire : ∀ a, Runs (r.law a none).dyn (V a)
  columns : BoxComparison r X V
  images : BoxComparison r Y W
  graph : ∀ a d, Even d → ∀ t n (w : Mixed n) z,
    Graph (numberPower r a k) (X a (d,t) n w z) (Y a (d,t) n w z)
  limit : ∀ a n (L : Terms n) z, Graph (numberPower r a k) (combine (V a) L z) (combine (W a) L z)

namespace BoxGraphs
variable (B : BoxGraphs r k X Y V W)
include B

theorem graphsOnBox (hj : 1 ≤ j) (hK : IsCompact K) (w : Pattern n) (d : List (Fin n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ a : Site, a.g = g → a.s = s → InBox a j → ∀ l ≥ N, Even l → ∀ t z, z ∈ K →
      ∃ u v x y, ColumnAt (r.law a (some (l,t))).dyn w z.1 d z.2 u ∧
        ColumnAt (r.law a none).dyn w z.1 d z.2 v ∧
        Graph (numberPower r a k) u x ∧ Graph (numberPower r a k) v y ∧
        dist u v < ε ∧ dist x y < ε := by
  let L := derivatives c.hbar w d
  have hf := (B.columns.terms (g := g) (s := s) hj hK L).eventually (gt_mem_nhds hε)
  have hi := (B.images.terms (g := g) (s := s) hj hK L).eventually (gt_mem_nhds hε)
  obtain ⟨N,hN⟩ := boxEventually.mp (hf.and hi)
  refine ⟨max N (r.series.threshold g s),fun a hg hs ha l hl he t z hz => ?_⟩
  subst g s
  obtain ⟨hl,ht⟩ := max_le_iff.mp hl
  obtain ⟨hv,hy⟩ := hN a rfl rfl ha l hl he t z hz
  have h := B.finite a l he ht t
  refine ⟨_,_,_,_,h.mixed (oscillatorHalfStep _) w d z,
    (B.entire a).mixed (oscillatorHalfStep _) w d z,
    combineImages L z (fun u => B.graph a l he t n u z),
    B.limit a n L z,?_,?_⟩
  · rw [dist_comm]; exact hv
  · rw [dist_comm]; exact hy

theorem rankOnBox (hb : FiniteBounds r Y)
    (hj : 1 ≤ j) (hK : IsCompact K) (L : Terms n) :
    Tendsto (fun i => dist
      (rankOne ℂ (combine (W i.a) L i.z)
        (r.law i.a none).dyn.S.vacuum)
      (rankOne ℂ (combine (Y i.a i.m) L i.z)
        (r.law i.a (some i.m)).dyn.S.vacuum)) (boxTail g s j K) (𝓝 0) := by
  obtain ⟨M,hB⟩ := B.images.bound (g := g) (s := s) hj hK hb L
  have ht := ((B.columns.vacuumOnBox (g := g) (s := s) B.finite B.entire hj K).const_mul M).add
    (B.images.terms hj hK L)
  rw [mul_zero,zero_add] at ht
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [hB] with i hi
  exact (rankDistance _ _ _ _ (vacuumNorm _)).trans
    (add_le_add (mul_le_mul_of_nonneg_right hi dist_nonneg) le_rfl)

theorem projectedOnBox {S : Schedule r.series} (F : TrialFamily r S)
    (hi : ∀ a, (r.law a none).dyn.simple) (hb : FiniteBounds r Y)
    (hj : 1 ≤ j) (hK : IsCompact K) (w : Pattern n) (d : List (Fin n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ a : Site, a.g = g → a.s = s → InBox a j → ∀ l ≥ N, Even l → ∀ t z, z ∈ K →
      ∃ A B, Projected (r.law a (some (l,t))).dyn (numberPower r a k) w d z A ∧
        Projected (r.law a none).dyn (numberPower r a k) w d z B ∧
        dist A B < ε := by
  let L := derivatives c.hbar w d
  have h := B.rankOnBox (g := g) (s := s) hb hj hK L
  obtain ⟨N,hN⟩ := boxEventually.mp (h.eventually (gt_mem_nhds hε))
  refine ⟨max N (S.cut (max (S.index g s) j)),fun a hg hs ha l hl he t z hz => ?_⟩
  subst g s
  obtain ⟨hl,ht⟩ := max_le_iff.mp hl
  have hf := (F.finite a j hj ha l he ht t).1
  have hm : r.series.threshold a.g a.s ≤ l := by
    rw [← S.threshold _ _ a.hg a.hs]
    exact (S.grows.monotone (le_max_left _ _)).trans ht
  have hx := B.finite a l he hm t
  refine ⟨_,_,projectedLine hf.simple (hx.mixed (oscillatorHalfStep _) w d z)
    (combineImages L z (fun u => B.graph a l he t n u z)),
    projectedLine (hi a) ((B.entire a).mixed (oscillatorHalfStep _) w d z) (B.limit a n L z),?_⟩
  rw [dist_comm]
  exact hN a rfl rfl ha l hl he t z hz

end BoxGraphs

namespace FiniteData

variable (I : FiniteData p) (G : FiniteBlocks I.visits (I.visits.images k))

theorem vacuumOnBox (hj : 1 ≤ j) {Z : Type} (B : Set Z) :
    Tendsto (fun i => dist (I.regulator.law i.a none).dyn.S.vacuum
      (I.regulator.law i.a (some i.m)).dyn.S.vacuum) (boxTail g s j B) (𝓝 0) :=
  I.fixed.blocks.comparison.vacuumOnBox I.fixed.runs (fun a => (I.site a).2.2.1) hj B

theorem columnsOnBox (hb : FiniteBounds I.regulator I.visits.values)
    (hj : 1 ≤ j) (hK : IsCompact K) (w u : Pattern n) (d e : List (Fin n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ a : Site, a.g = g → a.s = s → InBox a j → ∀ l ≥ N, Even l → ∀ t z, z ∈ K →
      ColumnClose (I.regulator.law a (some (l,t))).dyn (I.regulator.law a none).dyn
        (LinearIsometryEquiv.refl ℂ _) w u d e z.1 z.2 ε :=
  I.fixed.blocks.columns hj hK hb I.fixed.runs (fun a => (I.site a).2.2.1) w u d e hε

theorem boxGraphs : BoxGraphs I.regulator k I.visits.values (I.visits.images k)
    I.fixed.blocks.limit (I.number G).blocks.limit :=
  ⟨I.fixed.runs,fun a => (I.site a).2.2.1,I.fixed.blocks.comparison,
    (I.number G).blocks.comparison,fun a d he t n w => (I.visits.number a d he t k n w).2,
    fun a _ => (I.number G).limitGraph a⟩

include G in
theorem graphsOnBox (hj : 1 ≤ j) (hK : IsCompact K) (w : Pattern n) (d : List (Fin n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ a : Site, a.g = g → a.s = s → InBox a j → ∀ l ≥ N, Even l → ∀ t z, z ∈ K →
      ∃ u v x y, ColumnAt (I.regulator.law a (some (l,t))).dyn w z.1 d z.2 u ∧
        ColumnAt (I.regulator.law a none).dyn w z.1 d z.2 v ∧
        Graph (numberPower I.regulator a k) u x ∧ Graph (numberPower I.regulator a k) v y ∧
        dist u v < ε ∧ dist x y < ε :=
  (I.boxGraphs G).graphsOnBox hj hK w d hε

theorem rankOnBox (hb : FiniteBounds I.regulator (I.visits.images k))
    (hj : 1 ≤ j) (hK : IsCompact K) (L : Terms n) :
    Tendsto (fun i => dist
      (rankOne ℂ (combine ((I.number G).blocks.limit i.a) L i.z)
        (I.regulator.law i.a none).dyn.S.vacuum)
      (rankOne ℂ (combine (I.visits.images k i.a i.m) L i.z)
        (I.regulator.law i.a (some i.m)).dyn.S.vacuum)) (boxTail g s j K) (𝓝 0) :=
  (I.boxGraphs G).rankOnBox hb hj hK L

include G in
theorem projectedOnBox (hb : FiniteBounds I.regulator (I.visits.images k))
    (hj : 1 ≤ j) (hK : IsCompact K) (w : Pattern n) (d : List (Fin n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ a : Site, a.g = g → a.s = s → InBox a j → ∀ l ≥ N, Even l → ∀ t z, z ∈ K →
      ∃ A B, Projected (I.regulator.law a (some (l,t))).dyn (numberPower I.regulator a k) w d z A ∧
        Projected (I.regulator.law a none).dyn (numberPower I.regulator a k) w d z B ∧
        dist A B < ε :=
  (I.boxGraphs G).projectedOnBox I.fixed.trials (fun a => (I.site a).1) hb hj hK w d hε

end FiniteData
end QG.Cutoffs
