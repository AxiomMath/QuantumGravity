import QG.Witness.PatternRecovery
import QG.Witness.Stages

/-! For the finite data the scalar tests are necessary and sufficient for one placement
satisfying the full fit. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Witness
open ScalarModel Construction Cutoffs

variable {c : Constants} {r : Regulator c} {C : Continuum c.hbar} {U : Placement r C}

/-- The entire and actual rectangles allow arbitrary switches even
to a new admissible degree and strength. -/
theorem selectedRectangle (fit : FullFit r C U) (bg bs : ℕ)
    (L : Setting bg bs r.series.threshold → Level) (hl : Eligible L) : Rectangle r C U bg bs L := by
  have aux {n : ℕ} (w v : Pattern n) (d e : List (Fin n)) (K : Set (Sample n)) (hK : IsCompact K)
      (ε : ℝ) (hε : 0 < ε) :
      ∃ N, ∀ i : Setting bg bs r.series.threshold, N ≤ i.g → N ≤ i.s →
        let A := (r.law (site i) (L i)).dyn
        A.simple ∧ ∀ z ∈ K, ColumnClose A C.D (U (site i)) w v d e z.1 z.2 ε := by
    obtain ⟨N,hN⟩ := bothCountTails fit bg bs w v d e hK hε
    refine ⟨N,fun i hg hs => ?_⟩
    rcases hl i with he | ⟨j,t,hj,ht,he⟩
    · exact hN i hg hs _ (Or.inr he)
    · exact hN {i with degree := j,wall := t,even := hj,later := ht} hg hs _ (Or.inl he)
  constructor
  · obtain ⟨N,hN⟩ := aux (n := 0) [] [] [] [] ∅ isCompact_empty 1 zero_lt_one
    exact ⟨N,fun i hg hs => (hN i hg hs).1⟩
  intro n w v d e K hK ε hε
  obtain ⟨N,hN⟩ := aux w v d e K hK ε hε
  exact ⟨N,fun i hg hs => (hN i hg hs).2⟩

theorem mixedOfFit {x : Realized c} (fit : FullFit x.Q.cutoff x.C x.Q.embed) : MixedCounts x := by
  intro bg bs L hl
  have h := (selectedRectangle fit bg bs L hl).limits
  exact ⟨h,Recognition.necessity _ x.C _ h.2.1⟩

variable {p : Plan c} (D : FiniteData p) {Z : Values C.H} (hz : Runs C.D Z)
  {J : Placement D.regulator C} (h : placedLimit D.regulator C J D.visits.values Z)
include hz h

theorem placedRectangles (bg bs : ℕ) :
    Rectangle D.regulator C J bg bs actualLevel ∧ Rectangle D.regulator C J bg bs (fun _ => none) := by
  have hY (a : Site) : AtSite D.regulator D.visits.values a (D.fixed.blocks.limit a) :=
    (D.site a).2.2
  have hf := h bg bs
  have he := entireLimit hY hf
  have cf := hf.columns (A := fun i => (D.regulator.law (site i) (actualLevel i)).dyn)
    (.of_forall fun i => D.fixed.runs (site i) i.degree i.even i.later i.wall)
    (fun _ => oscillatorHalfStep _) hz (continuumHalfStep _)
  have ce := he.columns (A := fun i => (D.regulator.law (site i) none).dyn)
    (.of_forall fun i => (hY (site i)).1)
    (fun _ => oscillatorHalfStep _) hz (continuumHalfStep _)
  exact ⟨⟨D.fixed.trials.finiteSimple bg bs,fun n w v d e K hK ε hε =>
    Setting.eventually_removal.mp (cf n w v d e K hK ε hε)⟩,
    ⟨⟨0,fun i _ _ => (D.site (site i)).1⟩,fun n w v d e K hK ε hε =>
      Setting.eventually_removal.mp (ce n w v d e K hK ε hε)⟩⟩

def placedApproximation : Construction.Approximation c C :=
  ⟨p,D.operators,J,D.degree,fun g s => (placedRectangles D hz h g s).1,
    fun g s => (placedRectangles D hz h g s).2⟩

omit h

theorem placedIffFit : placedLimit D.regulator C J D.visits.values Z ↔ FullFit D.regulator C J :=
  ⟨fun k => (placedApproximation D hz k).fit,placedOfFit D.fixed.runs hz⟩

theorem scalarIffFit :
    ScalarTests D.regulator C D.visits.values Z ↔ ∃ V, FullFit D.regulator C V :=
  (scalarIff hz).trans (exists_congr fun _ => placedIffFit D hz)

end QG.Witness
