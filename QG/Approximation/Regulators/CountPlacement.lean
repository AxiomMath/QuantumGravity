import QG.Approximation.Regulators.Selected

/-! The chosen maps apply to the actual walled words on the very same realization. The threshold in each count pair is the geometric threshold of its series. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator

variable {c : Constants} {P : WeightedAxes} {C : Continuum c.hbar} {Z : Cutoffs.Values C.H}
    {F : TestLists} {m : ℕ → ℕ}

namespace Selected

variable (S : Selected c P Z F) (b : TestedSeries c P S.bands S.request m)

def placement : Placement b.data.regulator C := S.here

theorem estimate (s : Site) (hj : 0 < eligibleAt S.m (counts s))
    (hs : InBox (eligibleAt S.m (counts s)) s)
    {n : ℕ} {w : Cutoffs.Mixed n} {z : Cutoffs.Sample n}
    (hz : z ∈ F.bounded c.hbar n w (eligibleAt S.m (counts s)))
    {d : ℕ} (hd : Even d) (hi : b.series.threshold s.g s.s ≤ d) (u : Wall) :
    dist (S.here s (b.visits.values s (d,u) n w z)) (Z n w z) ≤
      (eligibleAt S.m (counts s) : ℝ)⁻¹ := by
  have hle : eligibleAt S.m (counts s) ≤ (counts s).index := Cutoffs.eligible_le ..
  obtain ⟨x,hx,he⟩ := b.benchmark (hs.mono (hle.trans (Nat.le_succ _)))
  have hc := (S.test (counts s) hj).2 (inside s hs) x hx n w z hz
  have ht : b.series.threshold = b.degrees.threshold := b.built.padded.threshold
  rw [ht] at hi
  have hn := ((he d hd hi).2 u).values (P.basis s) hz.2.1 (sample_bounded _ hz.2.2 w)
  rw [b.after s hd u] at hn
  rw [S.here_box hs,← countDemand_add hj]
  refine (dist_triangle _ _ _).trans (add_le_add ?_ hc)
  exact ((S.map (counts s) (inside s hs)).isometry.dist_eq _ _).trans_le hn

def stages : Cutoffs.StageTests b.data.regulator C (S.placement b) b.data.visits.values Z :=
  Cutoffs.StageTests.ofLists S.m (F.bounded c.hbar) (F.grows _) (F.covers _)
    fun _ _ s hj _ hs _ hz _ hd hi u => S.estimate b s hj hs hz hd hi u

theorem fit (hZ : Cutoffs.Runs C.D Z) : FullFit b.data.regulator C (S.placement b) :=
  b.data.fit hZ (S.stages b)

end Selected

theorem Prepares.realize (hp : Interpolates P c) (h : Prepares c P Z F) (m : ℕ → ℕ) :
    ∃ (S : Selected c P Z F) (b : TestedSeries c P S.bands S.request m),
      Nonempty (Cutoffs.StageTests b.data.regulator C (S.placement b) b.data.visits.values Z) := by
  obtain ⟨S⟩ := h.select
  obtain ⟨b⟩ := hp.tested S.bands S.request m
  exact ⟨S,b,⟨S.stages b⟩⟩

end QG.Approximation
