import QG.Approximation.GramKernels.CoherentRecipe

/-! Distinct multiplicity coordinates and all four reflected copies acquire distinct scalar shifts. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson


variable {k j r : ℕ} {H : Hilbert} {c : Constants} {C : Continuum c.hbar}
    {L : LabelLists} {V : ActivePlane} {D : Dynamics H c.hbar} {ε : ℝ}

def pitch (q : Fin r) := (q.val:ℝ)+1

def color (a : Stamp r) : FlagPoint :=
  (if a.1.1 then -pitch a.2 else pitch a.2,
    if a.1.1 then -(if a.1.2 then -pitch a.2 else pitch a.2)
    else if a.1.2 then -pitch a.2 else pitch a.2)

theorem pitch_pos (q : Fin r) : 0 < pitch q := by unfold pitch; positivity

theorem pitch_injective : Function.Injective (pitch (r := r)) := by
  intro q t h
  apply Fin.ext
  exact_mod_cast add_right_cancel h

theorem color_injective : Function.Injective (color (r := r)) := by
  rintro ⟨⟨a,b⟩,q⟩ ⟨⟨x,y⟩,t⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  have hq := pitch_pos q
  have ht := pitch_pos t
  have he : a = x ∧ q = t := by
    cases a <;> cases x <;> simp [color] at h₁ ⊢
    · exact pitch_injective h₁
    · linarith
    · linarith
    exact pitch_injective h₁
  obtain ⟨rfl,rfl⟩ := he
  have : b = y := by
    cases b <;> cases y <;> cases a <;> simp [color] at h₂ ⊢ <;> linarith
  rw [this]

def tint (f : Test) (q : Fin r) := flag f (pitch q,pitch q)

theorem color_action (f : Test) (m : Mirror) (q : Fin r) :
    m.act (tint f q) = flag f (color (m,q)) := by
  rcases m with ⟨_|_,_|_⟩ <;>
    simp [Mirror.act,tint,color,flag,scalarLabel,reverseLabel,scalarSlot,neg_smul]

namespace Expansion.Coordinates

variable {E : Expansion (c := c) V D k} (g : E.Coordinates)

def recipe (f : Test) : Recipe k where
  rank := g.rank
  count := E.count
  factor i q a := E.coeff i a * g.value i q a
  start i q a := E.anchor i a + tint f q

abbrev Place (i) := Stamp g.rank × Fin (E.count i)

def scalar (d : Levels k) (i) (a : g.Place i) :=
  (1/2 : ℂ) * a.1.1.parity (d.sign i) * a.1.1.val (E.coeff i a.2 * g.value i a.1.2 a.2)

def point (i) (a : g.Place i) := a.1.1.act (E.anchor i a.2)

theorem response (d : Levels k) (f : Test) (i t) (w) :
    (g.recipe f).response d (fullForm c.hbar) i t w =
      ∑ a : g.Place i, ∑ b : g.Place t, conj (g.scalar d i a) * g.scalar d t b *
        samplePair (fullForm c.hbar) (g.point i a + flag f (color a.1))
          (g.point t b + flag f (color b.1)) w := by
  simp only [Recipe.response,Recipe.shift,Recipe.coeff,recipe,scalar,point,
    Mirror.add,color_action]
  rfl

end Expansion.Coordinates
end QG.Approximation
