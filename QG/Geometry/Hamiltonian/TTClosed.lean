import QG.Geometry.Constraints.FrameRoot
import QG.Geometry.Constraints.TTDensity

/-! The TT conditions cut out the closed subspace obtained by completing
the Schwartz labels in both weighted norms at once. -/

noncomputable section
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024
variable {s d : ℕ}

def tensorDiv (s d : ℕ) : SobMatrix (s+2) d →L[ℝ] SobVector (s+1) (d+1) :=
  ContinuousLinearMap.pi fun j => ∑ i,
    sobDeriv (s+1) d i ∘L ContinuousLinearMap.proj j ∘L ContinuousLinearMap.proj i

theorem tensorDiv_apply (M : SobMatrix (s+2) d) (j : Axis) :
    tensorDiv s d M j = ∑ i, sobDeriv (s+1) d i (M i j) := by
  simp only [tensorDiv, ContinuousLinearMap.pi_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

theorem tensorDiv_value (M : SobMatrix (s+2) d) (j : Axis) (x : Space3) :
    sobValue s (d+1) (tensorDiv s d M j) x =
      ∑ i, partialD (sobValue (s+1) d (M i j)) i x := by
  rw [tensorDiv_apply, map_sum, BoundedContinuousFunction.sum_apply]
  simp only [sobValue_deriv]

theorem tensorTT_iff (M : SobMatrix (s+2) d) :
    TensorTT (fun i j => sobValue (s+1) d (M i j)) ↔
      (∀ i j, M i j = M j i) ∧ (∑ i, M i i) = 0 ∧ tensorDiv s d M = 0 := by
  constructor
  · intro ht
    refine ⟨fun i j => sobValue_ext _ _ (congrFun (ht.symm i j)), ?_, ?_⟩
    · apply sobValue_ext
      intro x
      rw [map_sum, BoundedContinuousFunction.sum_apply, map_zero]
      exact ht.trace x
    · funext j
      apply sobValue_ext
      intro x
      rw [tensorDiv_value, Pi.zero_apply, map_zero]
      exact ht.div j x
  · rintro ⟨hs, ht, hd⟩
    constructor
    · intro i j
      rw [hs i j]
    · intro x
      rw [← BoundedContinuousFunction.sum_apply, ← map_sum, ht, map_zero]
      rfl
    · intro j x
      rw [← tensorDiv_value, hd, Pi.zero_apply, map_zero]
      rfl

theorem tensorTT_closed (s d : ℕ) :
    IsClosed {M : SobMatrix (s+2) d | TensorTT (fun i j => sobValue (s+1) d (M i j))} := by
  have he : {M : SobMatrix (s+2) d | TensorTT (fun i j => sobValue (s+1) d (M i j))} =
      (⋂ i, ⋂ j, {M | M i j = M j i}) ∩
      ({M | ∑ i, M i i = 0} ∩ {M | tensorDiv s d M = 0}) := by
    ext M
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, tensorTT_iff]
  rw [he]
  refine (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ ?_).inter
    ((isClosed_eq ?_ continuous_const).inter (isClosed_eq (tensorDiv s d).continuous continuous_const))
  all_goals fun_prop

theorem tt_data_closed (s : ℕ) : IsClosed {Z : FreeData s | (readData Z).IsTT} :=
  ((tensorTT_closed (s+1) 0).preimage (continuous_fst.comp continuous_fst)).inter
    ((tensorTT_closed s 1).preimage (continuous_fst.comp continuous_snd))

theorem tt_data_closure (s : ℕ) :
    closure (Set.range (includeLabel (s+1))) = {Z | (readData Z).IsTT} := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ (tt_data_closed _)
    rintro _ ⟨z, rfl⟩
    rw [Set.mem_ofPred_eq, readData_include]
    exact fields_tt z
  · exact fun Z => tt_approx Z

end QG.Geometry
