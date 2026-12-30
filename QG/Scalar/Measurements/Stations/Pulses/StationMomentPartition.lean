import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Range

open scoped BigOperators Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {β ι : Type} [Fintype β] [Fintype ι]

/-- Every value occurring in a slot also occurs in a slot of another factor. -/
def stationMomentPaired {α : Type} (x : β × Bool → α) : Prop :=
  ∀ b t, ∃ c u, c ≠ b ∧ x (b,t) = x (c,u)

/-- Group paired arrays by a representative slot for each value. -/
theorem stationMomentPartition (f : (β × Bool → ι) → ℝ) (hf : ∀ x, 0 ≤ f x)
    {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ π : β × Bool → β × Bool, stationMomentPaired π →
      (∑ z : Set.range π → ι, f (fun a => z ⟨π a, Set.mem_range_self a⟩)) ≤ M) :
    (∑ x : β × Bool → ι with stationMomentPaired x, f x) ≤
      (Fintype.card (β × Bool → β × Bool):ℝ)*M := by
  let rep {α : Type} (x : β × Bool → α) (y : Set.range x) : β × Bool :=
    Classical.choose y.property
  have rep_value {α : Type} (x : β × Bool → α) (y : Set.range x) :
      x (rep x y) = y.val := Classical.choose_spec y.property
  let partition (x : β × Bool → ι) (a : β × Bool) : β × Bool :=
    rep x ⟨x a, Set.mem_range_self a⟩
  have partition_value (x : β × Bool → ι) (a : β × Bool) :
      x (partition x a) = x a := rep_value x _
  have partition_paired (x : β × Bool → ι) (hx : stationMomentPaired x) :
      stationMomentPaired (partition x) := by
    intro b t
    obtain ⟨c, u, hcb, hval⟩ := hx b t
    exact ⟨c, u, hcb, congrArg (rep x) (Subtype.ext hval)⟩
  let paired : Finset (β × Bool → ι) := Finset.univ.filter stationMomentPaired
  change ∑ x ∈ paired, f x ≤ _
  calc
    ∑ x ∈ paired, f x =
        ∑ π : β × Bool → β × Bool, ∑ x ∈ paired with partition x = π, f x :=
      (Finset.sum_fiberwise paired partition f).symm
    _ ≤ ∑ _ : β × Bool → β × Bool, M := by
      apply Finset.sum_le_sum
      intro π _
      by_cases hπ : stationMomentPaired π
      · let encode (x : β × Bool → ι) (y : Set.range π) : ι := x (rep π y)
        have decode (x : β × Bool → ι) (hx : partition x = π) (a : β × Bool) :
            encode x ⟨π a, Set.mem_range_self a⟩ = x a := by
          let y : Set.range π := ⟨π a, Set.mem_range_self a⟩
          have hslots : partition x (rep π y) = partition x a := by
            rw [hx]
            exact rep_value π y
          change x (rep π y) = x a
          calc
            x (rep π y) = x (partition x (rep π y)) := (partition_value x _).symm
            _ = x (partition x a) := congrArg x hslots
            _ = x a := partition_value x a
        refine le_trans ?_ (hw π hπ)
        refine Finset.sum_le_sum_of_injOn encode ?_ (Finset.subset_univ _) ?_ ?_
        · intro x hx y hy hxy
          funext a
          rw [← decode x (Finset.mem_filter.mp hx).2 a,
            ← decode y (Finset.mem_filter.mp hy).2 a, hxy]
        · intro x hx
          exact le_of_eq (congrArg f (funext (decode x (Finset.mem_filter.mp hx).2))).symm
        · intro z _ _
          exact hf _
      · have hempty : paired.filter (fun x => partition x = π) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨hpaired, hpart⟩ := Finset.mem_filter.mp hx
          have hxpaired : stationMomentPaired x := (Finset.mem_filter.mp hpaired).2
          exact hπ (hpart ▸ partition_paired x hxpaired)
        rw [hempty, Finset.sum_empty]
        exact hM
    _ = (Fintype.card (β × Bool → β × Bool):ℝ)*M := by
      simp [nsmul_eq_mul]

/-- A two-slot array with a fixed background is determined by the two sampled values. -/
theorem stationMomentTwoSlots {α : Type} [Fintype α] (d : ι)
    (a b : α) (f : ι → ι → ℝ) :
    (∑ x : α → ι with ∀ j ∉ ({a,b} : Finset α), x j = d, (f (x a) (x b))^2) ≤
      ∑ i, ∑ j, (f i j)^2 := by
  rw [← Fintype.sum_prod_type' (fun i j => (f i j)^2)]
  refine Finset.sum_le_sum_of_injOn (fun x : α → ι => (x a, x b))
    ?_ (Finset.subset_univ _) (fun _ _ => le_rfl) (fun p _ _ => sq_nonneg (f p.1 p.2))
  intro x hx y hy hxy
  have hxd := (Finset.mem_filter.mp hx).2
  have hyd := (Finset.mem_filter.mp hy).2
  funext j
  by_cases hja : j = a
  · subst j
    exact congrArg Prod.fst hxy
  by_cases hjb : j = b
  · subst j
    exact congrArg Prod.snd hxy
  have hj : j ∉ ({a,b} : Finset α) := by simp [hja, hjb]
  exact (hxd j hj).trans (hyd j hj).symm

end QG.Scalar.Measurements.Stations
