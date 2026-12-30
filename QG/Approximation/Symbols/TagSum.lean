import QG.Approximation.Symbols.Annular
import QG.Approximation.Symbols.Dilate

/-! A finite superposition of tags has a single annular support, independent of the derivative floor and the readout field. -/

noncomputable section
open Set Filter Finset
open scoped Topology
namespace QG.Approximation
open ScalarModel

variable {g s n a b : ℕ}

theorem unshaped_zero (j : SourceTensor) (i : Slot g s) (k : Space3) :
    unshaped 0 j i k = 0 := by
  funext r t
  cases i <;> cases j <;>
    simp [unshaped,Slot.source,tensorSlot,scalarSlot,channel]

theorem unshaped_sum {ι : Type} (S : Finset ι) (f : ι → Columns g s)
    (j : SourceTensor) (i : Slot g s) (k : Space3) :
    unshaped (∑ x ∈ S, f x) j i k = ∑ x ∈ S, unshaped (f x) j i k := by
  classical
  induction S using Finset.induction with
  | empty => rw [sum_empty,sum_empty,unshaped_zero]
  | insert x S h ih => rw [sum_insert h,sum_insert h,unshaped_add,ih]

theorem Annular.sum {ι : Type} (S : Finset ι) {f : ι → Columns g s} (h : ∀ x, Annular (f x)) :
    Annular (∑ x ∈ S, f x) := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [sum_empty]
    exact ⟨⟨1,zero_lt_one,fun _ _ _ _ => unshaped_zero ..⟩,
      ⟨1,zero_lt_one,fun _ _ _ _ => unshaped_zero ..⟩⟩
  | insert x S h' ih =>
    obtain ⟨r,hr,hr'⟩ := (h x).inner
    obtain ⟨s,hs,hs'⟩ := ih.inner
    obtain ⟨R,hR,hR'⟩ := (h x).outer
    obtain ⟨T,hT,hT'⟩ := ih.outer
    rw [sum_insert h']
    refine ⟨⟨min r s,lt_min hr hs,fun j i k hk => ?_⟩,
      ⟨max R T,lt_max_of_lt_left hR,fun j i k hk => ?_⟩⟩
    · rw [unshaped_add,hr' j i _ (le_min_iff.mp hk).1,hs' j i _ (le_min_iff.mp hk).2,add_zero]
    rw [unshaped_add,hR' j i _ (max_lt_iff.mp hk).1,hT' j i _ (max_lt_iff.mp hk).2,add_zero]

theorem ideal_sum (D : Direction) (A : ℕ) (q : Fin n → Columns g s)
    (j : SourceTensor) (i : Slot g s) (θ : Box a b) (k : Space3) :
    ideal D A (∑ x, q x) j i (θ,k) = ∑ x, ideal D A (q x) j i (θ,k) := by
  simp only [ideal,unshaped_sum,smul_sum]

theorem Annular.continuous {q : Columns g s} (h : Annular q)
    (D : Direction) (A : ℕ) (j : SourceTensor) (i : Slot g s) :
    Continuous (ideal (a := a) (b := b) D A q j i) := by
  have hu : Dilates q 0 (enlarged q 0) := fun _ hr => enlarged_apply hr q
  obtain ⟨R,hR⟩ := (h.exact hu D a b A).exists
  rw [← hR]
  exact tuned_continuous _ _ _ _ _ _ _

end QG.Approximation
