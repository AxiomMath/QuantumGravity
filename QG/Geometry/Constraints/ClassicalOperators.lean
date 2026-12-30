import QG.Geometry.Constraints.VectorInverse
import QG.Geometry.Constraints.NormComparison
import QG.Geometry.Constraints.ConstraintEquations

/-! The completed scalar and longitudinal inverses give the actual
Euclidean differential equations on their continuous representatives. -/

noncomputable section
open Filter
open scoped Topology BoundedContinuousFunction
namespace QG.Geometry
open ScalarModel

theorem sobValue_hess (s : ℕ) (i j : Axis) (u : Sob (s+3) 0) :
    ⇑(sobValue s 2 (sobHess (s+1) i j u)) =
      partialD (partialD (sobValue (s+2) 0 u) j) i := by
  rw [sobValue_deriv, sobValue_deriv]
  rfl

theorem sobValue_lap (s : ℕ) (u : Sob (s+3) 0) :
    ⇑(sobValue s 2 (sobLap (s+1) 0 u)) = grad2 (sobValue (s+2) 0 u) := by
  funext x
  rw [← sobHess_trace, map_sum, BoundedContinuousFunction.sum_apply]
  simp only [sobValue_hess, grad2]

theorem sobValue_vectorLap (s : ℕ) (u : SobVector (s+3) 0) (i : Axis) :
    ⇑(sobValue s 2 (sobVectorLap (s+1) u i)) =
      vectorLap (fun j => ⇑(sobValue (s+2) 0 (u j))) i := by
  let v := fun j => ⇑(sobValue (s+2) 0 (u j))
  have hd (j : Axis) : Differentiable ℝ (partialD (v j) j) := by
    dsimp only [v]
    rw [sobValue_deriv]
    exact (sobValue_smooth _ _ _).differentiable (by simp)
  funext x
  rw [sobVectorLap_apply, map_add, map_smul, map_sum, BoundedContinuousFunction.add_apply,
    BoundedContinuousFunction.smul_apply, BoundedContinuousFunction.sum_apply, smul_eq_mul,
    sobValue_lap, vectorLap]
  unfold divergence
  rw [partialD_sum _ (f := fun j => partialD (v j) j) (fun j _ => hd j x)]
  simp only [sobValue_hess]
  rfl

theorem laplace_classical_iff (s : ℕ) (u : Sob (s+3) 0) (v : Sob (s+1) 2) :
    lapInv (s+1) v = u ↔ grad2 (sobValue (s+2) 0 u) = ⇑(sobValue s 2 v) := by
  rw [← sobValue_lap]
  constructor
  · rintro rfl
    rw [sobLap_lapInv]
  · intro h
    rw [← sobValue_ext _ v (congrFun h), lapInv_sobLap]

theorem vector_classical_iff (s : ℕ) (u : SobVector (s+3) 0) (v : SobVector (s+1) 2) :
    vectorInv (s+1) v = u ↔
      vectorLap (fun j => ⇑(sobValue (s+2) 0 (u j))) = fun i => ⇑(sobValue s 2 (v i)) := by
  constructor
  · rintro rfl
    funext i
    rw [← sobValue_vectorLap, sobVectorLap_vectorInv]
  · intro h
    have he : sobVectorLap (s+1) u = v := by
      funext i
      apply sobValue_ext
      rw [sobValue_vectorLap, h]
      exact fun _ => rfl
    rw [← he, vectorInv_sobVectorLap]

/-- Each ordered derivative below the Sobolev cutoff has the weighted
analytic bound used in PlaneBounds. -/
theorem sobValue_derivative_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s d : ℕ} {U : E → Sob (s+1) d} (ha : AnalyticAt ℝ U 0)
    (a : List Axis) (hl : a.length ≤ s) :
    Decay (3+4*(d+a.length)) (fun y => spatialDerivative (sobValue s d (U y)) a) := by
  induction a using List.reverseRecOn generalizing s d with
  | nil => exact sobValue_decay ha
  | append_singleton a i ih =>
    cases s with
    | zero => simp at hl
    | succ s =>
      have h := ih (d := d+1) (s := s)
        (((sobDeriv (s+1) d i).analyticAt _).comp ha) (by simpa using hl)
      rw [List.length_append, List.length_singleton,
        ← Nat.add_assoc d, Nat.add_right_comm d a.length]
      simp only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil,
        sobValue_deriv]
      exact h

end QG.Geometry
