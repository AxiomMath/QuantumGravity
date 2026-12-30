import QG.Construction.Elementary

/-! Rechoose the degree and wall at each setting, allowing the entire
oscillator too, with the same identification at every level. -/

namespace QG.Cutoffs
open ScalarModel Construction

variable {c : Constants} {r : Regulator c} {C : Continuum c.hbar} {U : Placement r C}
    {bg bs : ℕ}

/-- The threshold is fixed before choosing between any admissible
walled degree and the entire oscillator at every setting. -/
structure AllLevels (r : Regulator c) (C : Continuum c.hbar) (U : Placement r C)
    (bg bs : ℕ) : Prop where
  simple : ∃ N, ∀ i : Setting bg bs r.series.threshold, N ≤ i.g → N ≤ i.s → ∀ l,
    (l = none ∨ ∃ d w, Even d ∧ r.series.threshold i.g i.s ≤ d ∧ l = some (d,w)) →
      (r.law (site i) l).dyn.simple
  columns : ∀ n (w v : Pattern n) (d e : List (Fin n)) (K : Set (Params n × (Fin n → ℝ))),
    IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i : Setting bg bs r.series.threshold,
      N ≤ i.g → N ≤ i.s → ∀ l,
      (l = none ∨ ∃ d w, Even d ∧ r.series.threshold i.g i.s ≤ d ∧ l = some (d,w)) →
      ∀ z ∈ K, ColumnClose (r.law (site i) l).dyn C.D (U (site i)) w v d e z.1 z.2 ε

theorem together (hf : Rectangle r C U bg bs actualLevel)
    (hi : Rectangle r C U bg bs (fun _ => none)) : AllLevels r C U bg bs := by
  constructor
  · obtain ⟨M,hM⟩ := hf.simple
    obtain ⟨N,hN⟩ := hi.simple
    refine ⟨max M N, fun i hg hs l hl => ?_⟩
    rcases hl with he | ⟨d,w,hd,ht,he⟩
    · rw [he]
      exact hN i (le_of_max_le_right hg) (le_of_max_le_right hs)
    · rw [he]
      exact hM {i with degree := d, wall := w, even := hd, later := ht}
        (le_of_max_le_left hg) (le_of_max_le_left hs)
  · intro n w v d e K hK ε hε
    obtain ⟨M,hM⟩ := hf.columns n w v d e K hK ε hε
    obtain ⟨N,hN⟩ := hi.columns n w v d e K hK ε hε
    refine ⟨max M N, fun i hg hs l hl z hz => ?_⟩
    rcases hl with he | ⟨j,t,hj,ht,he⟩
    · rw [he]
      exact hN i (le_of_max_le_right hg) (le_of_max_le_right hs) z hz
    · rw [he]
      exact hM {i with degree := j, wall := t, even := hj, later := ht}
        (le_of_max_le_left hg) (le_of_max_le_left hs) z hz

theorem allLevels (I : Construction.Approximation c C) (bg bs : ℕ) :
    AllLevels I.operators.regulator C I.place bg bs :=
  together (I.finite bg bs) (I.entire bg bs)

theorem selectRectangle (hf : Rectangle r C U bg bs actualLevel)
    (hi : Rectangle r C U bg bs (fun _ => none))
    (L : Setting bg bs r.series.threshold → Level)
    (hl : ∀ i, L i = none ∨ ∃ d w, Even d ∧ r.series.threshold i.g i.s ≤ d ∧
      L i = some (d,w)) : Rectangle r C U bg bs L := by
  have h := together hf hi
  constructor
  · obtain ⟨N,hN⟩ := h.simple
    exact ⟨N,fun i hg hs => hN i hg hs _ (hl i)⟩
  · intro n w v d e K hK ε hε
    obtain ⟨N,hN⟩ := h.columns n w v d e K hK ε hε
    exact ⟨N,fun i hg hs => hN i hg hs _ (hl i)⟩

theorem selected (I : Construction.Approximation c C) (bg bs : ℕ)
    (L : Setting bg bs I.plan.series.threshold → Level)
    (hl : ∀ i, L i = none ∨ ∃ d w, Even d ∧ I.plan.series.threshold i.g i.s ≤ d ∧
      L i = some (d,w)) :
    Rectangle I.operators.regulator C I.place bg bs L :=
  selectRectangle (I.finite bg bs) (I.entire bg bs) L hl

theorem selectedTests (I : Construction.Approximation c C) (bg bs : ℕ)
    (L : Setting bg bs I.plan.series.threshold → Level)
    (hl : ∀ i, L i = none ∨ ∃ d w, Even d ∧ I.plan.series.threshold i.g i.s ≤ d ∧
      L i = some (d,w)) :
    CountLimits I.operators.regulator C I.place bg bs L ∧
      Tests (I.operators.regulator.array bg bs L) C.kernel C.extended :=
  let h := (selected I bg bs L hl).limits
  ⟨h,Recognition.necessity _ C _ h.2.1⟩

end QG.Cutoffs
