import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.NormNum

/- The full tail in `sp:I:fit`. At a fixed pair of box sizes, all shapes, all later even
degrees and all wall values occur in every tail. -/

open Filter

noncomputable section
namespace QG

abbrev Shape (b : ℕ) := ℕ → Set.Icc (-(b : ℝ)) b

structure Setting (bg bs : ℕ) (J : ℕ → ℕ → ℕ) where
  g : ℕ
  s : ℕ
  g_pos : 0 < g
  s_pos : 0 < s
  shapeG : Shape bg
  shapeS : Shape bs
  degree : ℕ
  even : Even degree
  later : J g s ≤ degree
  wall : Set.Icc (1 : ℝ) 2

namespace Setting

variable {bg bs : ℕ} {J : ℕ → ℕ → ℕ}

def removal (bg bs : ℕ) (J : ℕ → ℕ → ℕ) : Filter (Setting bg bs J) :=
  comap (fun a => min a.g a.s) atTop

theorem eventually_removal {P : Setting bg bs J → Prop} :
    (∀ᶠ a in removal bg bs J, P a) ↔ ∃ n, ∀ a, n ≤ a.g → n ≤ a.s → P a := by
  rw [removal, eventually_comap, eventually_atTop]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, fun a hg hs => hn _ (le_min hg hs) a rfl⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rintro _ hg a rfl
    exact hn a (hg.trans (min_le_left _ _)) (hg.trans (min_le_right _ _))

def diagonal (bg bs : ℕ) (J : ℕ → ℕ → ℕ) (n : ℕ) : Setting bg bs J where
  g := n + 1
  s := n + 1
  g_pos := Nat.succ_pos n
  s_pos := Nat.succ_pos n
  shapeG := fun _ => ⟨0, by simp⟩
  shapeS := fun _ => ⟨0, by simp⟩
  degree := J (n + 1) (n + 1) + J (n + 1) (n + 1)
  even := ⟨_, rfl⟩
  later := Nat.le_add_right _ _
  wall := ⟨1, by norm_num⟩

/-- The diagonal supplies witnesses of nonemptiness. The equivalence above
    quantifies over all rectangles. -/
instance removal_neBot : (removal bg bs J).NeBot := by
  apply comap_neBot_iff.mpr
  intro t ht
  obtain ⟨n, hn⟩ := mem_atTop_sets.mp ht
  exact ⟨diagonal bg bs J n, hn _ (le_min (Nat.le_succ n) (Nat.le_succ n))⟩

end Setting
end QG
