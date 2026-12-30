import QG.Approximation.Symbols.Frames

/-! Enumerate finite batches, and remove zero Gram–Schmidt steps without losing the order of the spans. -/

noncomputable section
open Set Submodule InnerProductSpace
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel

variable {V : Type}

namespace Batches
variable (s : ℕ → Finset V)

def start (j : ℕ) : ℕ := ∑ l ∈ Finset.range j, ((s l).card + 1)

theorem start_succ (j : ℕ) : start s (j+1) = start s j + (s j).card + 1 := by
  rw [start, Finset.sum_range_succ, add_assoc]
  rfl

theorem strict : StrictMono (start s) :=
  strictMono_nat_of_lt_succ fun j => by rw [start_succ]; omega

theorem reaches (n : ℕ) : ∃ j, n < start s (j+1) :=
  ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) ((strict s).id_le (n+1))⟩

def stage (n : ℕ) := Nat.find (reaches s n)

theorem stage_le {n j : ℕ} : stage s n ≤ j ↔ n < start s (j+1) := by
  refine ⟨fun h => ?_,fun h => Nat.find_min' (reaches s n) h⟩
  exact (Nat.find_spec (reaches s n)).trans_le ((strict s).monotone (Nat.succ_le_succ h))

theorem stage_ge {n j : ℕ} : j ≤ stage s n ↔ start s j ≤ n := by
  cases j with
  | zero => simp [start]
  | succ j => rw [← not_lt, Nat.lt_succ_iff, stage_le, not_lt]

variable [Zero V]

def item (n : ℕ) : V :=
  let j := stage s n
  if h : n - start s j < (s j).card then ((s j).equivFin.symm ⟨_,h⟩).val else 0

theorem item_spec (n : ℕ) : item s n ∈ s (stage s n) ∨ item s n = 0 := by
  unfold item
  dsimp only
  split
  · exact Or.inl (Subtype.property _)
  · exact Or.inr rfl

theorem capture (j : ℕ) : (s j : Set V) ⊆ item s '' Iio (start s (j+1)) := by
  intro x hx
  let k := (s j).equivFin ⟨x,hx⟩
  have hk := k.isLt
  let n := start s j + k.val
  have hn : n < start s (j+1) := by rw [start_succ]; unfold n; omega
  have he : stage s n = j := le_antisymm ((stage_le s).mpr hn)
    ((stage_ge s).mpr (Nat.le_add_right _ _))
  refine ⟨n,hn,?_⟩
  unfold item
  rw [he]
  simp only [n, Nat.add_sub_cancel_left, hk, dite_true]
  exact congrArg Subtype.val ((s j).equivFin.symm_apply_apply ⟨x,hx⟩)

end Batches

variable [AddCommGroup V] [Module ℝ V]

/-- For each new prefix the endpoint in the input is at least as large.
A repeated centre and a zero test are both allowed. -/
theorem prune [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    (T : V →ₗ[ℝ] SliceL2) (hT : Function.Injective T)
    (a : ℕ → V) (ha : LinearIndependent ℝ a) (f : ℕ → V)
    (hf : Dense (span ℝ (range f) : Set V)) :
    ∃ v : ℕ → V, Orthonormal ℝ (T ∘ v) ∧ Dense (span ℝ (range v) : Set V) ∧
      ∀ n, ∃ k, n ≤ k ∧ span ℝ (v '' Iio n) = span ℝ (f '' Iio k) := by
  let w := gramSchmidtNormed ℝ (T ∘ f)
  let B := {j : ℕ | w j ≠ 0}
  have he : span ℝ (range w) = (span ℝ (range f)).map T := by
    rw [map_span, ← range_comp]
    exact (span_gramSchmidtNormed_range (T ∘ f)).trans (span_gramSchmidt ℝ _)
  have hex (i : ℕ) : ∃ x : V, T x = w i := by
    have hi : w i ∈ span ℝ (range w) := subset_span (mem_range_self _)
    rw [he] at hi
    obtain ⟨x,_,hx⟩ := hi
    exact ⟨x,hx⟩
  choose u hu using hex
  have hall : span ℝ (u '' B) = span ℝ (range f) := by
    apply map_injective_of_injective hT
    rw [map_span, ← he, image_image]
    simp_rw [hu]
    refine le_antisymm (span_mono (image_subset_range _ _)) (span_le.mpr ?_)
    rintro _ ⟨j,rfl⟩
    by_cases hj : w j = 0
    · rw [hj]; exact zero_mem _
    · exact subset_span ⟨j,hj,rfl⟩
  have hInf : Infinite B := by
    refine ⟨fun h => ?_⟩
    have hfin := (Set.toFinite B).image u
    let : Finite (u '' B) := hfin.to_subtype
    have : FiniteDimensional ℝ (span ℝ (u '' B)) := FiniteDimensional.span_of_finite _ hfin
    rw [← hall] at hf
    have hsub : range a ⊆ ↑(span ℝ (u '' B)) := fun x _ =>
      (span ℝ (u '' B)).closed_of_finiteDimensional.closure_subset (hf x)
    exact (Infinite.not_finite (α := ℕ)) (ha.finite_of_le_span_finite a _ hsub)
  let b := Nat.Subtype.orderIsoOfNat B
  let idx := fun i => (b i).val
  have hi : StrictMono idx := fun _ _ h => b.strictMono h
  refine ⟨u ∘ idx,?_,?_,fun n => ⟨idx n,hi.id_le n,?_⟩⟩
  · have ht : T ∘ (u ∘ idx) = w ∘ idx := funext fun i => hu _
    rw [ht]
    exact (gramSchmidtNormed_orthonormal' (𝕜 := ℝ) (T ∘ f)).comp b b.injective
  · have hu' : range (u ∘ idx) = u '' B := by
      change range ((u ∘ (Subtype.val : B → ℕ)) ∘ b) = _
      rw [b.surjective.range_comp, range_comp, Subtype.range_coe]
    rw [hu', hall]
    exact hf
  apply map_injective_of_injective hT
  rw [map_span, map_span, image_image, image_image]
  change span ℝ ((T ∘ u ∘ idx) '' Iio n) = span ℝ ((T ∘ f) '' Iio (idx n))
  rw [← span_gramSchmidt_Iio ℝ (T ∘ f), ← span_gramSchmidtNormed]
  change span ℝ ((T ∘ u ∘ idx) '' Iio n) = span ℝ (w '' Iio (idx n))
  rw [show T ∘ u ∘ idx = w ∘ idx from funext fun _ => hu _]
  refine le_antisymm (span_mono ?_) (span_le.mpr ?_)
  · rintro _ ⟨j,hj,rfl⟩
    exact ⟨idx j,hi hj,rfl⟩
  rintro _ ⟨j,hj,rfl⟩
  by_cases hz : w j = 0
  · rw [hz]; exact zero_mem _
  obtain ⟨i,hi'⟩ := b.surjective ⟨j,hz⟩
  have hij : idx i = j := congrArg Subtype.val hi'
  exact subset_span ⟨i, hi.lt_iff_lt.mp (hij.trans_lt hj), congrArg w hij⟩

end QG.Approximation
