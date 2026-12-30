import QG.Approximation.Symbols.Parameters

/-! Volume I, `sp:I:ct:one-action`. Number positive rectangles in order of increasing total
count, breaking ties by tensor count. Stage zero is the initial jet. -/

noncomputable section
open Set
namespace QG.Approximation
open ScalarModel

def offset : ℕ → ℕ
  | 0 => 0
  | n+1 => offset n + n + 1

theorem offset_mono : Monotone offset := by
  apply monotone_nat_of_le_succ
  intro n
  rw [offset]
  omega

theorem le_offset (n : ℕ) : n ≤ offset n := by
  cases n <;> rw [offset]
  omega

def countIndex (g s : ℕ) := offset (g+s-2) + g

theorem le_countIndex (g s : ℕ) (hg : 0 < g) :
    g ≤ countIndex g s ∧ s ≤ countIndex g s := by
  unfold countIndex
  have := le_offset (g+s-2)
  omega

theorem count_mono {g s g' s' : ℕ} (hg : g ≤ g') (hs : s ≤ s') :
    countIndex g s ≤ countIndex g' s' :=
  Nat.add_le_add (offset_mono (by omega : g+s-2 ≤ g'+s'-2)) hg

theorem earlier_misses {g s g' s' : ℕ} (h : countIndex g s < countIndex g' s') :
    g < g' ∨ s < s' := by
  by_contra! h'
  exact h.not_ge (count_mono h'.1 h'.2)

structure Counts where
  g : ℕ
  s : ℕ
  hg : 0 < g
  hs : 0 < s

namespace Counts

def index (a : Counts) := countIndex a.g a.s

theorem pos (a : Counts) : 0 < a.index :=
  a.hg.trans_le (le_countIndex _ _ a.hg).1

theorem total_lt (a b : Counts) (h : a.g+a.s < b.g+b.s) : a.index < b.index := by
  have ha := a.hg
  have ha' := a.hs
  have hb := b.hg
  have hc := offset_mono (show a.g+a.s-2+1 ≤ b.g+b.s-2 by omega)
  rw [offset] at hc
  unfold index countIndex
  omega

theorem index_injective : Function.Injective index := by
  intro a b he
  have h₁ : ¬a.g+a.s < b.g+b.s := fun h => he.not_lt (total_lt _ _ h)
  have h₂ : ¬b.g+b.s < a.g+a.s := fun h => he.symm.not_lt (total_lt _ _ h)
  have eq : a.g+a.s = b.g+b.s := by omega
  unfold index countIndex at he
  rw [eq] at he
  obtain ⟨_,_,_,_⟩ := a
  obtain ⟨_,_,_,_⟩ := b
  congr <;> simp_all

def succ (a : Counts) : Counts :=
  if h : a.s = 1 then ⟨1, a.g+1, by decide, by omega⟩
  else ⟨a.g+1, a.s-1, by omega, by have := a.hs; omega⟩

theorem index_succ (a : Counts) : a.succ.index = a.index + 1 := by
  have hg := a.hg
  have hs := a.hs
  unfold succ
  split
  · rename_i e
    simp only [index, countIndex, e]
    rw [show 1 + (a.g+1) - 2 = a.g + 1 - 2 + 1 by omega, offset]
    omega
  · simp only [index, countIndex]
    rw [show a.g+1 + (a.s-1) = a.g+a.s by omega]
    omega

def visit : ℕ → Counts
  | 0 => ⟨1,1,by decide,by decide⟩
  | n+1 => (visit n).succ

theorem index_visit (n : ℕ) : (visit n).index = n+1 := by
  induction n with
  | zero => rfl
  | succ n h => rw [visit, index_succ, h]

theorem visit_index (a : Counts) : visit (a.index-1) = a := by
  apply index_injective
  rw [index_visit, Nat.sub_add_cancel a.pos]

theorem visit_misses {i j : ℕ} (h : i < j) :
    (visit i).g < (visit j).g ∨ (visit i).s < (visit j).s :=
  earlier_misses (show (visit i).index < (visit j).index by
    rw [index_visit, index_visit]; omega)

end Counts

def counts (a : Site) : Counts := ⟨a.g, a.s, a.hg, a.hs⟩

def InBox (b : ℕ) (a : Site) : Prop :=
  (∀ j, |a.tensor j| ≤ b) ∧ ∀ j, |a.scalar j| ≤ b

theorem InBox.mono {b b' : ℕ} {a : Site} (ha : InBox b a) (h : b ≤ b') : InBox b' a :=
  ⟨fun i => (ha.1 i).trans (Nat.cast_le.mpr h), fun i => (ha.2 i).trans (Nat.cast_le.mpr h)⟩

theorem covered (a : Site) : ∃ b : ℕ, 1 ≤ b ∧ InBox b a := by
  obtain ⟨g, hg⟩ := a.tensorBound
  obtain ⟨s, hs⟩ := a.scalarBound
  refine ⟨max 1 (max g s), le_max_left _ _, fun j => (hg j).trans ?_, fun j => (hs j).trans ?_⟩
  · exact Nat.cast_le.mpr ((le_max_left g s).trans (le_max_right _ _))
  · exact Nat.cast_le.mpr ((le_max_right g s).trans (le_max_right _ _))

theorem setting_box {bg bs : ℕ} {J : ℕ → ℕ → ℕ} (i : Setting bg bs J) :
    InBox (max bg bs) (site i) :=
  ⟨fun j => (abs_le.mpr (i.shapeG j).property).trans (Nat.cast_le.mpr (le_max_left _ _)),
    fun j => (abs_le.mpr (i.shapeS j).property).trans (Nat.cast_le.mpr (le_max_right _ _))⟩

theorem eventually_assigned {bg bs : ℕ} {J : ℕ → ℕ → ℕ} (i : Setting bg bs J)
    (hg : bg ≤ i.g) (hs : bs ≤ i.s) : InBox (counts (site i)).index (site i) := by
  have h := le_countIndex i.g i.s i.g_pos
  exact (setting_box i).mono (max_le (hg.trans h.1) (hs.trans h.2))

/-- Clipping is for auxiliary band data only. -/
def clip (b : ℕ) (θ : ShapeData) : Shape b :=
  fun j => Set.projIcc (-(b:ℝ)) b (by simp) (θ j)

theorem clip_preserves {b : ℕ} {θ : ShapeData} (h : ∀ j, |θ j| ≤ b) :
    (parameter (clip b θ)).val = θ := by
  funext j
  exact congrArg Subtype.val (Set.projIcc_of_mem (by simp) (abs_le.mp (h j)))

theorem continuous_clip (b : ℕ) : Continuous (clip b) := by
  apply continuous_pi
  intro j
  exact continuous_projIcc.comp (continuous_apply j)

end QG.Approximation
