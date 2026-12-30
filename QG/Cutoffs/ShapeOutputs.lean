import QG.Cutoffs.ShapeGround
import QG.Cutoffs.ShapeDamped
import QG.Cutoffs.PaddedBounds

/-! The comparisons in `sp:I:ct:action` with common cutoffs on shape boxes. The two counts
here are fixed, with no lower bound on their size. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs.PaddedData
open ScalarModel Construction Oscillator Spectral QG.Geometry QG.Approximation

variable {c : Constants} {F : WeightedAxes} {C : Chart c} {b : Series}
    {hp : ∀ a, PlaneBounds C (liftLinear (F.basis a))}
    {q : Degrees} {r : References (F.plan C b hp)}
    (D : PaddedData (F.plan C b hp) q r)
    {g s j n : ℕ} {K : Set (Sample n)}

private theorem onSites {Z : Type} (b : Series) {K : Set Z} (err : Site → ℕ × Wall → Z → ℝ)
    {ε : ℝ} (h : ∀ A : Counts, ∀ᶠ m in shapeTail A j b, ∀ t : Shapes j × K,
      err (shapeSite A t.1) m t.2 < ε) :
    ∃ N, ∀ a : Site, a.g = g → a.s = s → InBox a j → ∀ d ≥ N, Even d →
      ∀ w z, z ∈ K → err a (d,w) z < ε := by
  by_cases hg : 0 < g ∧ 0 < s
  · obtain ⟨N,hN⟩ := degreeEventually.mp (h ⟨g,s,hg.1,hg.2⟩)
    refine ⟨max N (b.threshold g s),fun a ha hb hc d hd he w z hz => ?_⟩
    subst g s
    obtain ⟨θ,hθ⟩ := hc.represents
    have ht := hN d (le_of_max_le_left hd) he (le_of_max_le_right hd) w (θ,⟨z,hz⟩)
    change err (boxSite hg.1 hg.2 θ) (d,w) z < ε at ht
    rwa [show boxSite hg.1 hg.2 θ = a from hθ] at ht
  exact ⟨0,fun a ha hb => (hg ⟨ha ▸ a.hg,hb ▸ a.hs⟩).elim⟩

theorem comparison : BoxComparison D.direct.regulator D.visits.values D.direct.values := by
  intro g s j hj n u K hK ε hε
  exact onSites b (j := j) (K := K)
    (fun a m z => dist (D.direct.values a n u z) (D.visits.values a m n u z))
    (fun A => Metric.tendstoUniformly_iff.mp (D.uniformColumn A j hj hK u) ε hε)

theorem imageComparison (k : ℕ) :
    BoxComparison D.direct.regulator (D.visits.images k) (fun a => D.direct.images a k) := by
  intro g s j hj n u K hK ε hε
  exact onSites b (j := j) (K := K)
    (fun a m z => dist (D.direct.images a k n u z) (D.visits.images k a m n u z))
    (fun A => Metric.tendstoUniformly_iff.mp (D.uniformGround A j hj hK u k) ε hε)

theorem boxGraphs (k : ℕ) :
    BoxGraphs D.direct.regulator k D.visits.values (D.visits.images k)
      D.direct.values (fun a => D.direct.images a k) :=
  ⟨D.direct.finiteRuns,fun a => (D.direct.atSite a).1,D.comparison,D.imageComparison k,
    fun a d he t n w => (D.visits.number a d he t k n w).2,
    fun a _ L z => combineImages L z fun u => D.direct.graph a k u z⟩

theorem columnsOnBox (hj : 1 ≤ j) (hK : IsCompact K) (w u : Pattern n) (d e : List (Fin n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ a : Site, a.g = g → a.s = s → InBox a j → ∀ l ≥ N, Even l → ∀ t z, z ∈ K →
      ColumnClose (D.direct.regulator.law a (some (l,t))).dyn (D.direct.regulator.law a none).dyn
        (LinearIsometryEquiv.refl ℂ _) w u d e z.1 z.2 ε :=
  D.comparison.columns hj hK D.finiteBounds D.direct.finiteRuns
    (fun a => (D.direct.atSite a).1) w u d e hε

theorem graphsOnBox (k : ℕ) (hj : 1 ≤ j) (hK : IsCompact K) (w : Pattern n) (d : List (Fin n))
    {ε : ℝ} (hε : 0 < ε) :
    let r := D.direct.regulator
    ∃ N, ∀ a : Site, a.g = g → a.s = s → InBox a j → ∀ l ≥ N, Even l → ∀ t z, z ∈ K →
      ∃ u v x y, ColumnAt (r.law a (some (l,t))).dyn w z.1 d z.2 u ∧
        ColumnAt (r.law a none).dyn w z.1 d z.2 v ∧
        Graph (numberPower r a k) u x ∧ Graph (numberPower r a k) v y ∧
        dist u v < ε ∧ dist x y < ε :=
  (D.boxGraphs k).graphsOnBox hj hK w d hε

theorem projectedOnBox (k : ℕ) (hj : 1 ≤ j) (hK : IsCompact K) (w : Pattern n) (d : List (Fin n))
    {ε : ℝ} (hε : 0 < ε) :
    let r := D.direct.regulator
    ∃ N, ∀ a : Site, a.g = g → a.s = s → InBox a j → ∀ l ≥ N, Even l → ∀ t z, z ∈ K →
      ∃ A B, Projected (r.law a (some (l,t))).dyn (numberPower r a k) w d z A ∧
        Projected (r.law a none).dyn (numberPower r a k) w d z B ∧ dist A B < ε :=
  (D.boxGraphs k).projectedOnBox D.direct.trials (fun a => (D.direct.site a).1)
    (D.imageBounds k) hj hK w d hε

theorem dampedTerms (β : Decay) (k : ℕ) (hK : IsCompact K) (L : Terms n) :
    Tendsto (fun i : BoxSample (Sample n) => dist (combineOp (D.direct.damped i.a β k) L i.z)
      (combineOp (D.visits.damped i.a i.m β k) L i.z)) (boxTail g s j K) (𝓝 0) := by
  refine sumTermsLimit (l := boxTail g s j K) (E := fun i : BoxSample (Sample n) => Op (D.direct.regulator.H i.a))
    (X := fun i w => D.direct.damped i.a β k n w i.z)
    (Y := fun i w => D.visits.damped i.a i.m β k n w i.z) L ?_
  intro w
  refine (boxTendsto fun _ => dist_nonneg).mpr fun ε hε => ?_
  exact onSites b (j := j) (K := K)
    (fun a m z => dist (D.direct.damped a β k n w z) (D.visits.damped a m β k n w z))
    (fun A => Metric.tendstoUniformly_iff.mp (D.uniformDamped A j β k hK w) ε hε)

theorem exponentialOnBox (β : Decay) (k : ℕ) (hK : IsCompact K) (w : Pattern n)
    (d : List (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    let r := D.direct.regulator
    ∃ N, ∀ a : Site, a.g = g → a.s = s → InBox a j → ∀ l ≥ N, Even l → ∀ t z, z ∈ K →
      let T := numberPower r a k
      let R := rootInput c.quantum (r.coordinates a) β.val
      ∃ A B, After (r.law a (some (l,t))).dyn T R w d z A ∧
        After (r.law a none).dyn T R w d z B ∧ dist A B < ε := by
  let I := D.direct
  have h := D.dampedTerms (g := g) (s := s) (j := j) β k hK (Cutoffs.derivatives c.hbar w d)
  obtain ⟨N,hN⟩ := boxEventually.mp (h.eventually (gt_mem_nhds hε))
  refine ⟨N,fun a hg hs ha l hl he t z hz => ?_⟩
  have heq : I.regulator.law a (some (l,t)) = I.visits.walled a (l,t) := by
    rw [Visits.walled,dite_eq_left he]
    exact siteLaw_even _ _ _ _ _ he _
  change ∃ A B, After (I.regulator.law a (some (l,t))).dyn _ _ w d z A ∧ _
  rw [heq]
  refine ⟨_,_,afterOfRuns (I.visits.dampedRuns a he t β) (oscillatorHalfStep _)
    (I.visits.dampedGraph a he t β k) w d z,afterOfRuns (I.smoothedRuns a β) (oscillatorHalfStep _)
    (I.dampedGraph a β k) w d z,?_⟩
  erw [dist_comm]
  exact hN a hg hs ha l hl he t z hz

end QG.Cutoffs.PaddedData
