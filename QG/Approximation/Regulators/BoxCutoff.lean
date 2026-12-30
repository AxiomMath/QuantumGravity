import QG.Approximation.Regulators.BoxMajorants
import QG.Approximation.Symbols.Columns
import Mathlib.Topology.UrysohnsLemma

/-! One continuous cutoff for a finite set of relative trial neighborhoods. The cutoff is applied to the completed auxiliary sum on the full envelope. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {a b i : ℕ}

def InnerBox (i : ℕ) (θ : Box a b) :=
  (∀ j, |(θ.1 j : ℝ)| ≤ i) ∧ ∀ j, |(θ.2 j : ℝ)| ≤ i

theorem closed_inner (i a b : ℕ) : IsClosed {θ : Box a b | InnerBox i θ} := by
  unfold InnerBox
  rw [ofPred_and]
  apply IsClosed.inter <;> rw [ofPred_forall] <;> apply isClosed_iInter <;>
    intro j <;> apply isClosed_le _ continuous_const <;> fun_prop

theorem Counts.inner (A : Counts) (θ : Box a b) :
    InBox i (A.box θ) ↔ InnerBox i θ := Iff.rfl

def inside (s : Site) (h : InBox b s) : Box b b :=
  (fun j => ⟨s.tensor j,abs_le.mp (h.1 j)⟩,fun j => ⟨s.scalar j,abs_le.mp (h.2 j)⟩)

theorem site_inside (s : Site) (h : InBox b s) : (counts s).box (inside s h) = s := rfl

theorem eventually_counts {α : Type*} {l : Filter α} (i : ℕ) {P : Counts → α → Prop}
    (h : ∀ A, A.index ≤ i → ∀ᶠ x in l, P A x) : ∀ᶠ x in l, ∀ A, A.index ≤ i → P A x := by
  have ht : ∀ᶠ x in l, ∀ j ∈ Finset.range i, P (Counts.visit j) x := by
    rw [eventually_all_finset]
    intro j hj
    exact h _ (by rw [Counts.index_visit]; exact Finset.mem_range.mp hj)
  filter_upwards [ht] with x hx A hA
  have he := hx (A.index-1) (Finset.mem_range.mpr ((Nat.sub_lt A.pos one_pos).trans_le hA))
  rwa [Counts.visit_index] at he

theorem simultaneous_switch {P : Counts → Box a b → Prop}
    (h : ∀ A, A.index ≤ i → ∀ θ, InnerBox (i+1) θ → ∀ᶠ η in 𝓝 θ, P A η) :
    ∃ χ : Box a b → ℝ, Continuous χ ∧ (∀ θ, χ θ ∈ Icc (0:ℝ) 1) ∧
      (∀ θ, InnerBox (i+1) θ → χ θ = 0) ∧
      ∀ θ, χ θ < 1 → ∀ A, A.index ≤ i → P A θ := by
  let V := {θ | ∀ A, A.index ≤ i → P A θ}
  have hv : {θ : Box a b | InnerBox (i+1) θ} ⊆ interior V := fun θ hθ =>
    mem_interior_iff_mem_nhds.mpr (eventually_counts i (P := P) (fun A ha => h A ha θ hθ))
  obtain ⟨χ,h₀,h₁,hχ⟩ := exists_continuous_zero_one_of_isClosed
    (closed_inner _ _ _) isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hv)
  refine ⟨χ,χ.continuous,hχ,fun _ ht => h₀ ht,fun θ ht => ?_⟩
  have hi : θ ∈ interior V := by
    by_contra hθ
    exact ht.ne (h₁ hθ)
  exact interior_subset hi

end QG.Approximation
