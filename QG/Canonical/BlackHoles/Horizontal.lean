import QG.ScalarModel.BlackHoles.Stationary

/-! One vacuum and one spectator identification for a family of passive
oscillator maps, including the continuation to the old-field opening. -/

noncomputable section
open scoped InnerProductSpace Classical

namespace QG.Canonical.Horizontal
open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw

def ages (l : Tag) : Set ℝ :=
  {u | u/M l ∈ Set.Icc 0 (last l+2)} ∪ Set.uIcc 0 (opens (key l))

theorem working_mem {l : Tag} {u : ℝ} (h : u/M l ∈ Set.Icc 0 (last l+2)) :
    u ∈ ages l := Or.inl h

theorem opening_mem (l : Tag) : opens (key l) ∈ ages l :=
  Or.inr Set.right_mem_uIcc

theorem approach_mem {l : Tag} {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ opens (key l)) :
    u ∈ ages l := Or.inr (Set.mem_uIcc_of_le h₀ h₁)

variable {α : Type} {K H : Hilbert}

def word (W : α → Op K) (g : List α) (v : K.E) : K.E :=
  (g.map W).prod v

/-- The seed is the vacuum of the entering packet directions, with the
whole unused sector adjoined. Its output and the representation of each
retained spectator are fixed throughout the passive lift. -/
structure Lift (D : Set ℝ) (f : ℝ → Iso K H) (A : α → Op K) (B : ℝ → α → Op H)
    (packet : Set α) where
  rest : Hilbert
  seed : Iso rest K
  anchor : Iso rest H
  dense : Dense (Submodule.span ℂ
    {v | ∃ g : List α, (∀ a ∈ g, a ∈ packet) ∧ ∃ z, v = word A g (seed z)} : Set K.E)
  fixed : ∀ u ∈ D, ∀ z, f u (seed z) = anchor z
  transport : ∀ u ∈ D, ∀ a ∈ packet, ∀ v, f u (A a v) = B u a (f u v)

variable {D : Set ℝ} {f : ℝ → Iso K H} {A : α → Op K} {B : ℝ → α → Op H}
  {packet : Set α} (G : Lift D f A B packet)

theorem Lift.onWord {u : ℝ} (hu : u ∈ D) (g : List α) (hg : ∀ a ∈ g, a ∈ packet)
    (z : G.rest.E) :
    f u (word A g (G.seed z)) = word (B u) g (G.anchor z) := by
  induction g with
  | nil => simpa [word] using G.fixed u hu z
  | cons a g ih =>
    have ha := hg a (List.mem_cons_self ..)
    have ht : ∀ b ∈ g, b ∈ packet := fun b hb => hg b (List.mem_cons_of_mem a hb)
    change f u (A a (word A g (G.seed z))) = B u a (word (B u) g (G.anchor z))
    rw [G.transport u hu a ha, ih ht]

theorem Lift.mixed {u v : ℝ} (hu : u ∈ D) (hv : v ∈ D)
    (g h : List α) (hg : ∀ a ∈ g, a ∈ packet) (hh : ∀ a ∈ h, a ∈ packet)
    (z w : G.rest.E) :
    ⟪f u (word A g (G.seed z)), f v (word A h (G.seed w))⟫_ℂ =
      ⟪word (B u) g (G.anchor z), word (B v) h (G.anchor w)⟫_ℂ := by
  rw [G.onWord hu g hg z, G.onWord hv h hh w]

theorem Lift.unique {u : ℝ} (hu : u ∈ D) {F : Iso K H}
    (fixed : ∀ z, F (G.seed z) = G.anchor z)
    (transport : ∀ a ∈ packet, ∀ v, F (A a v) = B u a (F v)) :
    f u = F := by
  let S := {v | ∃ g : List α, (∀ a ∈ g, a ∈ packet) ∧ ∃ z, v = word A g (G.seed z)}
  have candidate (g : List α) (hg : ∀ a ∈ g, a ∈ packet) (z : G.rest.E) :
      F (word A g (G.seed z)) = word (B u) g (G.anchor z) := by
    induction g with
    | nil => simpa [word] using fixed z
    | cons a g ih =>
      have ha := hg a (List.mem_cons_self ..)
      have ht : ∀ b ∈ g, b ∈ packet := fun b hb => hg b (List.mem_cons_of_mem a hb)
      change F (A a (word A g (G.seed z))) = B u a (word (B u) g (G.anchor z))
      rw [transport a ha, ih ht]
  have agree : (Submodule.span ℂ S : Set K.E) ⊆ {v | f u v = F v} := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨g, hg, z, rfl⟩ := hv
      exact (G.onWord hu g hg z).trans (candidate g hg z).symm
    | zero => simp
    | add x y hx hy ihx ihy =>
      change f u (x+y) = F (x+y)
      rw [map_add, map_add, ihx, ihy]
    | smul r x hx ih =>
      change f u (r • x) = F (r • x)
      rw [map_smul, map_smul, ih]
  have closed := isClosed_eq (f u).continuous F.continuous
  have all := closure_minimal agree closed
  have dense : Dense (Submodule.span ℂ S : Set K.E) := G.dense
  rw [dense.closure_eq] at all
  ext v
  exact all (Set.mem_univ v)

end QG.Canonical.Horizontal
