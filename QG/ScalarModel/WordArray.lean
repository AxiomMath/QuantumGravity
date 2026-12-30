import QG.Foundations.WordContinuity

/-! Volume I · Bounded part shared with the registration and recognition proofs. All
carriers here live in Type. An index is an allowed setting, including both counts. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.ScalarModel

structure Hilbert where
  E : Type
  [group : NormedAddCommGroup E]
  [product : InnerProductSpace ℂ E]
  [complete : CompleteSpace E]
  [separable : TopologicalSpace.SeparableSpace E]

attribute [instance] Hilbert.group Hilbert.product Hilbert.complete Hilbert.separable

instance hilbertSort : CoeSort Hilbert Type := ⟨Hilbert.E⟩

abbrev Op (H : Hilbert) := H.E →L[ℂ] H.E
abbrev Iso (H K : Hilbert) := H.E →ₗᵢ[ℂ] K.E
abbrev Unitary (H K : Hilbert) := H.E ≃ₗᵢ[ℂ] K.E

/-- Settings may depend on the counts. Both counts vary over positive integers. -/
structure Grid where
  Index : Type
  g : Index → ℕ
  s : Index → ℕ
  g_pos : ∀ i, 0 < g i
  s_pos : ∀ i, 0 < s i
  covers : ∀ g' s' : ℕ, 0 < g' → 0 < s' → ∃ i, g i = g' ∧ s i = s'

def Grid.tail (A : Grid) : Filter A.Index :=
  comap (fun i => min (A.g i) (A.s i)) atTop

theorem Grid.rectangle (A : Grid) {p : A.Index → Prop} :
    (∀ᶠ i in A.tail, p i) ↔ ∃ n, ∀ i, n ≤ A.g i → n ≤ A.s i → p i := by
  rw [tail, eventually_comap, eventually_atTop]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, fun i hg hs => hn _ (le_min hg hs) i rfl⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rintro _ hn' i rfl
    exact hn i (hn'.trans (min_le_left _ _)) (hn'.trans (min_le_right _ _))

instance Grid.nonemptyTail (A : Grid) : A.tail.NeBot := by
  apply comap_neBot_iff.mpr
  intro t ht
  obtain ⟨n, hn⟩ := mem_atTop_sets.mp ht
  obtain ⟨i, hg, hs⟩ := A.covers (n+1) (n+1) (Nat.succ_pos _) (Nat.succ_pos _)
  exact ⟨i, hn _ (le_min (hg.symm ▸ Nat.le_succ n) (hs.symm ▸ Nat.le_succ n))⟩

/-- The special grid used by the construction, including both shape boxes. -/
def boxGrid (bg bs : ℕ) (J : ℕ → ℕ → ℕ) : Grid where
  Index := Setting bg bs J
  g := Setting.g
  s := Setting.s
  g_pos := Setting.g_pos
  s_pos := Setting.s_pos
  covers g s hg hs :=
    ⟨⟨g, s, hg, hs, fun _ => ⟨0, by simp⟩, fun _ => ⟨0, by simp⟩,
      J g s + J g s, ⟨_, rfl⟩, Nat.le_add_right _ _, ⟨1, by norm_num⟩⟩, rfl, rfl⟩

theorem boxGrid_tail (bg bs : ℕ) (J : ℕ → ℕ → ℕ) :
    (boxGrid bg bs J).tail = Setting.removal bg bs J := rfl

abbrev Gram (Z : Type) := Matrix (Word Z) (Word Z) ℂ

/-- No compactness or convergence in the labels is required of the array. -/
structure WordNet (Z : Type) [AddCommGroup Z] (hbar : ℝ) where
  grid : Grid
  H : grid.Index → Hilbert
  S : ∀ i, System Z (H i).E hbar
  sigma : Z → Z → ℝ
  pairing : ∀ z w, Tendsto (fun i => (S i).sigma z w) grid.tail (𝓝 (sigma z w))

variable {Z : Type} [AddCommGroup Z] [TopologicalSpace Z] {hbar : ℝ}

abbrev K1 (A : WordNet Z hbar) (k : Gram Z) : Prop :=
  WordContinuity A.S A.grid.tail k

/-- The pilot gives a bounded Weyl system on the completed word space. -/
def boundedLimit {A : WordNet Z hbar} {k : Gram Z} (h : K1 A k) :
    GramLimit A.S A.grid.tail :=
  h.gram A.pairing

theorem orbitTest {A : WordNet Z hbar} {k : Gram Z} (h : K1 A k)
    (v : (boundedLimit h).Space) :
    (Continuous fun z => (boundedLimit h).act (.disp z) v) ∧
    (Continuous fun t => (boundedLimit h).act (.wait t) v) :=
  ⟨h.displacement A.pairing v, h.wait A.pairing v⟩

end QG.ScalarModel
