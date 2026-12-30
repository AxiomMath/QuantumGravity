import QG.Approximation.Symbols.Complete
import QG.Approximation.Symbols.Perturbation
import QG.Approximation.Symbols.Schedule
import QG.Geometry.Constraints.Gauge
import Mathlib.Topology.Baire.CompleteMetrizable

/-! Countably many closed coordinate balls give a Baire space of perturbations. Finite changes preserve Schwartz density by an algebraic finite-rank inverse. -/

noncomputable section
open Set Submodule Filter Topology TopologicalSpace
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Geometry

theorem transverse_closed : IsClosed (transverseTraceless : Set TensorTest) := by
  have eq : (transverseTraceless : Set TensorTest) =
      (⋂ i, ⋂ j, {q | q i j = q j i}) ∩
      {q | ∑ i, q i i = 0} ∩
      (⋂ j, {q | ∑ i, testD i (q i j) = 0}) := by
    ext q
    simp only [mem_inter_iff,mem_iInter,mem_ofPred_eq]
    constructor
    · intro hq
      let u : TT := ⟨q,hq⟩
      exact ⟨⟨(tt_spec u).1,tt_trace u⟩,tt_div u⟩
    rintro ⟨⟨hs,ht⟩,hd⟩
    refine subset_span ⟨hs,fun x => ?_,fun j x => ?_⟩
    · have h := congrArg (fun f : Test => f x) ht
      simpa only [sum_apply,zero_apply] using h
    have h := congrArg (fun f : Test => f x) (hd j)
    simpa only [sum_apply,zero_apply,testD_apply] using h
  rw [eq]
  have proj (i j : Axis) : Continuous (fun q : TensorTest => q i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact ((isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (proj i j) (proj j i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => proj i i) continuous_const)).inter
    (isClosed_iInter fun j => isClosed_eq (continuous_finsetSum _ fun i _ =>
      (testD i).continuous.comp (proj i j)) continuous_const)

theorem tensor_complete : IsCompletelyMetrizableSpace TT := by
  have : IsCompletelyMetrizableSpace Test := schwartz_complete
  exact transverse_closed.isCompletelyMetrizableSpace

variable {V : Type} [AddCommGroup V] [Module ℝ V] (L : V →ₗ[ℝ] Slice) (a : ℕ → V)

def allowed (b : ℕ → V) : Prop := ∀ i, control (L (b i - a i)) ≤ allowance i
abbrev Changes := {b : ℕ → V // allowed L a b}

theorem allowance_pos (i : ℕ) : 0 < allowance i := by unfold allowance; positivity

def unchanged : Changes L a :=
  ⟨a,fun i => by simp only [sub_self,map_zero]; exact (allowance_pos i).le⟩

variable {L a}

theorem Changes.small (b : Changes L a) (ho : Orthonormal ℝ (flatMap L ∘ a)) :
    Perturbation L a b.val :=
  ⟨ho,fun _ => (Finset.sum_le_sum fun i _ => b.property i).trans
    ((allowance_sum.summable.sum_le_tsum _ (fun i _ => (allowance_pos i).le)).trans_eq
      allowance_sum.tsum_eq)⟩

theorem Perturbation.move_surjective {b : ℕ → V} (h : Perturbation L a b)
    (hL : Function.Injective L) (n : ℕ) : Function.Surjective (move L a b n) := by
  let v (i : Fin n) := b i - a i
  let S := span ℝ (range v)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (finite_range v)
  have hi (x : V) : increment L a b n x ∈ S := by
    rw [increment_apply]
    exact S.sum_mem fun i hi => S.smul_mem _
      (subset_span (mem_range_self (f := v) ⟨i,Finset.mem_range.mp hi⟩))
  let T : S →ₗ[ℝ] S := (move L a b n).restrict fun x hx => S.add_mem hx (hi x)
  have ht : Function.Injective T := fun _ _ he =>
    Subtype.ext (h.move_injective hL n (congrArg Subtype.val he))
  intro y
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective ht ⟨_,hi y⟩
  have e : move L a b n x = increment L a b n y := congrArg Subtype.val hx
  refine ⟨y - ↑x,?_⟩
  rw [map_sub,e]
  exact add_sub_cancel_right _ _

variable [TopologicalSpace V] [IsTopologicalAddGroup V]

theorem changes_complete [IsCompletelyMetrizableSpace V] (hL : Continuous L) (a : ℕ → V) :
    IsCompletelyMetrizableSpace (Changes L a) := by
  have hc : IsClosed {b | allowed L a b} := by
    rw [show {b | allowed L a b} =
      ⋂ i, {b : ℕ → V | control (L (b i - a i)) ≤ allowance i} from
        by ext; simp [allowed]]
    exact isClosed_iInter fun i => isClosed_le
      (continuous_control.comp (hL.comp ((continuous_apply i).sub continuous_const))) continuous_const
  exact hc.isCompletelyMetrizableSpace

variable [ContinuousSMul ℝ V]

theorem continuous_move (hL : Continuous L) (a b : ℕ → V) (n : ℕ) :
    Continuous (move L a b n) := by
  have hf : Continuous (flatMap L) := inL2.continuous.comp hL
  change Continuous fun v => v + increment L a b n v
  simp_rw [increment_apply]
  exact continuous_id.add (continuous_finsetSum _ fun _ _ =>
    (continuous_const.inner (𝕜 := ℝ) hf).smul continuous_const)

theorem Perturbation.finite_dense {b : ℕ → V} (h : Perturbation L a b)
    (hL : Continuous L) (hi : Function.Injective L)
    (ha : Dense (span ℝ (range a) : Set V)) {n : ℕ} (hb : ∀ i ≥ n, b i = a i) :
    Dense (span ℝ (range b) : Set V) := by
  have he : b = move L a b n ∘ a := by
    funext i
    rcases lt_or_ge i n with hi|hi
    · exact (h.move_axis hi).symm
    change b i = a i + increment L a b n (a i)
    rw [hb i hi,increment_apply,Finset.sum_eq_zero,add_zero]
    intro j hj
    have hn : j ≠ i := ne_of_lt ((Finset.mem_range.mp hj).trans_le hi)
    have he := orthonormal_iff_ite.mp h.orthogonal j i
    simp only [Function.comp_apply,ite_eq_right hn] at he
    rw [he,zero_smul]
  rw [he, range_comp, ← map_span]
  exact (h.move_surjective hi n).denseRange.dense_image (continuous_move hL a b n) ha

end QG.Approximation
