import QG.Cutoffs.RootTests
import QG.Spectral.Weights

/-! Recover the undifferentiated runs and every mixed derivative from
the operator tests in just the requested output order. Invert the
number power only on the left, leaving the input unchanged. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Construction Oscillator Spectral

variable {c : Constants} {p : Plan c} {k n g s j : ℕ}

namespace RootTests

variable {V : Visits p} (G : RootTests V k) (β : Decay) (a : Site)

def unweighted : Products (p.H a) := fun n w z =>
  inversePower (number c.quantum (p.coordinates a)) k * G.limit β a n w z

theorem graph (n : ℕ) (w : Mixed n) (z : Sample n) (v : (p.H a).E) :
    Graph (numberOp c.quantum (p.coordinates a) k) (G.unweighted β a n w z v)
      (G.limit β a n w z v) :=
  (inversePowerGraph (number_nonnegative _ _) (Nat.cast_nonneg k) _ _).mpr rfl

theorem raw (v : (p.H a).E) (w : Mixed n) (K : Set (Sample n)) (hK : IsCompact K) :
    TendstoUniformlyOn (fun m => atInput (V.damped a m β 0) v n w)
      (atInput (G.unweighted β a) v n w) (degreeTail a p.series) K := by
  let R := inversePower (number c.quantum (p.coordinates a)) k
  refine (R.uniformContinuous.comp_tendstoUniformlyOn (G.uniformInput β a v w K hK)).congr ?_
  exact degreeEventually.mpr ⟨0,fun d _ he _ t z _ =>
    (inversePowerGraph (number_nonnegative _ _) (Nat.cast_nonneg k) _ _).mp
      (V.dampedGraph a he t β k n w z v)⟩

end RootTests

namespace FiniteData
variable (I : FiniteData p) (G : RootTests I.visits k) (β : Decay) (a : Site)

theorem smoothTail (v : (p.H a).E) :
    ∀ᶠ m in degreeTail a p.series, Runs (I.regulator.law a (some m)).dyn
      (atInput (I.visits.damped a m β 0) v) (rootInput c.quantum (p.coordinates a) β.val v) :=
  degreeEventually.mpr ⟨0,fun d _ he _ t => by
    rw [I.wallEq a he]
    exact I.visits.dampedRuns a he t β v⟩

theorem smoothedRuns (v : (p.H a).E) :
    Runs (I.regulator.law a none).dyn (atInput (G.unweighted β a) v)
      (rootInput c.quantum (p.coordinates a) β.val v) := by
  let _ := degreeNonempty a p.series
  have h := I.smoothTail β a v
  have ht {n : ℕ} (w : Mixed n) (z : Sample n) :=
    (G.raw β a v w {z} isCompact_singleton).tendsto_at (Set.mem_singleton z)
  constructor
  · intro n z
    change G.unweighted β a n [] z v = rootInput c.quantum (p.coordinates a) β.val v
    exact tendsto_nhds_unique (ht [] z)
      (tendsto_const_nhds.congr' (h.mono fun _ hi => (hi.start n z).symm))
  · intro n b w z
    exact stepAtLimit (r := I.regulator) (a := a) b w z (I.degree.resolvents a)
      (I.degree.bottoms a) h (fun t => ht t z)
  · intro n w K hK
    exact (G.raw β a v w K hK).continuousOn
      (h.frequently.mono fun _ hi => hi.regular n w K hK)

theorem smoothed (w : Pattern n) (d : List (Fin n)) (z : Sample n) :
    After (I.regulator.law a none).dyn (numberOp c.quantum (p.coordinates a) k)
      (rootInput c.quantum (p.coordinates a) β.val) w d z
      (combineOp (G.limit β a) (derivatives c.hbar w d) z) :=
  afterOfRuns (I.smoothedRuns G β a) (oscillatorHalfStep _) (G.graph β a) w d z

theorem smoothedFinite {l : ℕ} (he : Even l) (t : Wall) (k : ℕ) (w : Pattern n)
    (d : List (Fin n)) (z : Sample n) :
    After (I.regulator.law a (some (l,t))).dyn (numberOp c.quantum (p.coordinates a) k)
      (rootInput c.quantum (p.coordinates a) β.val) w d z
      (combineOp (I.visits.damped a (l,t) β k) (derivatives c.hbar w d) z) := by
  rw [I.wallEq a he]
  exact afterOfRuns (I.visits.dampedRuns a he t β) (oscillatorHalfStep _)
    (I.visits.dampedGraph a he t β k) w d z

include G in
/-- The right exponential comparison in `sp:I:ct:comparison`. Each operator norm is on all
unit inputs, and the same threshold works on the full box. -/
theorem exponentialOnBox (hj : 1 ≤ j) (w : Pattern n) (d : List (Fin n))
    (K : Set (Sample n)) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ a : Site, a.g = g → a.s = s → InBox a j → ∀ l ≥ N, Even l → ∀ t z, z ∈ K →
      let T := numberOp c.quantum (p.coordinates a) k
      let R := rootInput c.quantum (p.coordinates a) β.val
      ∃ A B, After (I.regulator.law a (some (l,t))).dyn T R w d z A ∧
        After (I.regulator.law a none).dyn T R w d z B ∧ dist A B < ε := by
  have h := G.terms (g := g) (s := s) β hj (derivatives c.hbar w d) K hK
  obtain ⟨N,hN⟩ := boxEventually.mp (h.eventually (gt_mem_nhds hε))
  refine ⟨N,fun a hg hs ha l hl he t z hz =>
    ⟨_,_,I.smoothedFinite β a he t k w d z,I.smoothed G β a w d z,?_⟩⟩
  rw [dist_comm]
  exact hN a hg hs ha l hl he t z hz

end FiniteData
end QG.Cutoffs
