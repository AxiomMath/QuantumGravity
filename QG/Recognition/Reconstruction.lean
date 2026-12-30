import QG.ScalarModel.WordArray
import QG.Foundations.Targets

/-! K1. The limit lives on the completed word space. -/

noncomputable section
open Filter TopologicalSpace
open scoped InnerProductSpace Topology

namespace QG.Recognition

open ScalarModel

variable {Z : Type} [AddCommGroup Z] [TopologicalSpace Z]
    {hbar : ℝ} {A : WordNet Z hbar} {k : Gram Z}

/-- Assemble the actual bounded limit system from the scalar data. -/
def reconstruct (h : K1 A k) : System Z (boundedLimit h).Space hbar where
  hbar_pos := (A.S ((eventually_true A.grid.tail).exists.choose)).hbar_pos
  vacuum := (boundedLimit h).col []
  normalized := (boundedLimit h).normalized
  act := (boundedLimit h).act
  cancel := (boundedLimit h).undo
  stationary := (boundedLimit h).stationary
  wait_add := (boundedLimit h).wait_add
  sigma := A.sigma
  weyl := (boundedLimit h).weyl

theorem reconstructedColumn (h : K1 A k) (w : Word Z) :
    (reconstruct h).column w = (boundedLimit h).col w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [System.column, ih]
    exact (boundedLimit h).act_col a w

theorem reconstructedGram (h : K1 A k) (u v : Word Z) :
    ⟪(reconstruct h).column u, (reconstruct h).column v⟫_ℂ = k u v := by
  rw [reconstructedColumn, reconstructedColumn]
  exact (boundedLimit h).gram u v

theorem reconstructedTotal (h : K1 A k) :
    DenseRange (Finsupp.linearCombination ℂ (reconstruct h).column) := by
  rw [funext (reconstructedColumn h)]
  exact (boundedLimit h).kernel.total

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Approximate individual words before taking their complex span. -/
theorem denseWords [SeparableSpace Z] (S : System Z H hbar)
    (hd : ∀ v, Continuous fun z => S.act (.disp z) v)
    (hu : ∀ v, Continuous fun t => S.act (.wait t) v) :
    ∃ u : ℕ → Word Z, u 0 = [] ∧ ∀ w, S.column w ∈ closure (Set.range (S.column ∘ u)) := by
  let letter : ℕ ⊕ ℕ → Letter Z := Sum.elim
    (fun i => .disp (denseSeq Z i)) (fun i => .wait (denseSeq ℝ i))
  let words : List (ℕ ⊕ ℕ) → Word Z := List.map letter
  obtain ⟨enumerate, hen⟩ := (Set.countable_range words).exists_eq_range ⟨[], [], rfl⟩
  let u : ℕ → Word Z := fun n => Nat.casesOn n [] enumerate
  let D := Set.range (S.column ∘ words)
  have sub : D ⊆ Set.range (S.column ∘ u) := by
    rintro _ ⟨l, rfl⟩
    obtain ⟨m, hm⟩ := hen.subset (Set.mem_range_self l)
    exact ⟨m + 1, congrArg S.column hm⟩
  have step (i : ℕ ⊕ ℕ) : Set.MapsTo (S.act (letter i)) (closure D) (closure D) := by
    apply Set.MapsTo.closure _ (S.act _).continuous
    rintro _ ⟨l, rfl⟩
    exact ⟨i :: l, rfl⟩
  refine ⟨u, rfl, fun w => closure_mono sub ?_⟩
  induction w with
  | nil => exact subset_closure ⟨[], rfl⟩
  | cons b w ih =>
    rw [System.column]
    cases b with
    | disp z =>
      exact (denseRange_denseSeq Z).induction_on z
        (p := fun x => S.act (.disp x) (S.column w) ∈ closure D)
        (isClosed_closure.preimage (hd _)) (fun i => step (.inl i) ih)
    | wait t =>
      exact (denseRange_denseSeq ℝ).induction_on t
        (p := fun x => S.act (.wait x) (S.column w) ∈ closure D)
        (isClosed_closure.preimage (hu _)) (fun i => step (.inr i) ih)

theorem denseLimitWords [SeparableSpace Z] (h : K1 A k) :
    ∃ u : ℕ → Word Z, u 0 = [] ∧ ∀ w, (reconstruct h).column w ∈
      closure (Set.range ((reconstruct h).column ∘ u)) :=
  denseWords _ (fun v => (orbitTest h v).1) (fun v => (orbitTest h v).2)

theorem limitSeparable [SeparableSpace Z] (h : K1 A k) : SeparableSpace (boundedLimit h).Space := by
  obtain ⟨u, _, hu⟩ := denseLimitWords h
  let R := Set.range ((reconstruct h).column ∘ u)
  let V := (Submodule.span ℂ R).topologicalClosure
  have hs : IsSeparable (V : Set (boundedLimit h).Space) :=
    (Set.countable_range _).isSeparable.span.closure
  apply isSeparable_univ_iff.mp
  apply hs.mono
  intro x _
  refine (boundedLimit h).kernel.induction (P := fun v => v ∈ V)
    (Submodule.isClosed_topologicalClosure _) V.zero_mem (fun _ _ => V.add_mem) ?_ x
  intro a w
  apply V.smul_mem
  change (boundedLimit h).col w ∈ V
  rw [← reconstructedColumn h]
  exact Submodule.closure_subset_topologicalClosure_span R (hu w)

def wordHilbert [SeparableSpace Z] (h : K1 A k) : Hilbert where
  E := (boundedLimit h).Space
  separable := limitSeparable h

end QG.Recognition
