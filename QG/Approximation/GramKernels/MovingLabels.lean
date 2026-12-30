import QG.Approximation.GramKernels.FoldedWords
import QG.Approximation.GramKernels.MovingScalars
import QG.Approximation.GramKernels.PairingForms

/-! Unweighted compactness for the full-label pairings and the labels in every folded word. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel

variable {α : Type} {U : Ultrafilter α} {K : Set Label}
    {x y : α → Label} {h : ℝ} {L : LabelLists} {j : ℕ}

def L2Small (K : Set Label) := TotallyBounded (pairL2 '' K)

theorem L2Small.finite {K : Set Label} (hK : K.Finite) : L2Small K :=
  (hK.image pairL2).totallyBounded

theorem L2Small.union {T : Set Label} (hK : L2Small K) (hT : L2Small T) : L2Small (K ∪ T) := by
  rw [L2Small,image_union]
  exact TotallyBounded.union hK hT

theorem L2Small.neg (hK : L2Small K) : L2Small (Neg.neg '' K) := by
  unfold L2Small
  rw [image_image]
  simp only [map_neg]
  rw [← image_image]
  exact TotallyBounded.image hK uniformContinuous_neg

def LabelLists.signedPool (L : LabelLists) (j : ℕ) := L.pool j ∪ Neg.neg '' L.pool j

theorem L2Small.signed (hK : L2Small (L.pool j)) : L2Small (L.signedPool j) := hK.union hK.neg

theorem LabelLists.fold_pack {u v : List Pulse} (hu : L.tested j u) (hv : L.tested j v) :
    Pack (L.signedPool j) (j+j) (foldPair u v) := by
  refine ⟨by rw [fold_length]; exact Nat.add_le_add (pack hu).1 (pack hv).1,fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    have ht := (pack hu).2 a (List.mem_reverse.mp ha)
    cases a with
    | field z => exact Or.inl ht
    | move z => exact Or.inr ⟨_,ht,rfl⟩
  exact Or.inl ((pack hv).2 _ he)

abbrev LabelL2 := SliceL2 × SliceL2

def extendedForm (h : ℝ) (x y : LabelL2) : ℂ :=
  -(temp h : ℂ) * (↑(⟪x.1,y.1⟫_ℝ + ⟪x.2,y.2⟫_ℝ) +
    Complex.I * ↑(⟪x.1,y.2⟫_ℝ - ⟪x.2,y.1⟫_ℝ))

theorem extended_cont (h : ℝ) :
    Continuous (Function.uncurry (extendedForm h)) := by
  unfold Function.uncurry extendedForm
  fun_prop

def CompactInput (U : Ultrafilter α) (x : α → Label) :=
  ∃ u, Tendsto (fun i => pairL2 (x i)) U (𝓝 u)

theorem L2Small.input (hk : L2Small K) (hx : ∀ᶠ i in U, x i ∈ K) : CompactInput U x :=
  ultra_limit (tb_closure hk) (hx.mono fun _ hi => subset_closure (mem_image_of_mem pairL2 hi))

theorem CompactInput.const (U : Ultrafilter α) (a : Label) :
    CompactInput U (fun _ => a) := ⟨_,tendsto_const_nhds⟩

theorem CompactInput.form (hx : CompactInput U x) (hy : CompactInput U y) (h : ℝ) :
    ∃ z, Tendsto (fun i => fullForm h (x i) (y i)) U (𝓝 z) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨extendedForm h a b,?_⟩
  have ht := ((extended_cont h).tendsto (a,b)).comp (ha.prodMk_nhds hb)
  exact ht.congr (fun _ => rfl)

end QG.Approximation
