import QG.Scalar.Laboratory.Newton.Probes.NewtonHitTower
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-! Propagate norm approximation on every bounded count square by
passing to the quotient by the closed space of approximants. The
derivative at level n may involve the square through n + 1. -/

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem hit_quotient_bound (T S : Submodule ℂ E) (x y : E)
    {a : ℝ} (ha : 0 < a)
    (h : ∀ v ∈ S, ∃ w ∈ T, ‖y - w‖ ≤ a * ‖x - v‖) :
    ‖T.mkQL y‖ ≤ a * ‖S.mkQL x‖ := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨u,hu,hu'⟩ := Submodule.Quotient.norm_mk_lt (S.mkQL x) (div_pos hδ ha)
  have hv : x - u ∈ S := by
    apply (Submodule.Quotient.mk_eq_zero S).mp
    change S.mkQL (x - u) = 0
    rw [map_sub, sub_eq_zero]
    exact hu.symm
  obtain ⟨w,hw,hbound⟩ := h _ hv
  have hw' : T.mkQL w = 0 := (Submodule.Quotient.mk_eq_zero T).mpr hw
  rw [sub_sub_cancel] at hbound
  calc
    _ = ‖T.mkQL (y - w)‖ := by rw [map_sub,hw',sub_zero]
    _ ≤ ‖y - w‖ := Submodule.Quotient.norm_mk_le T _
    _ ≤ a * ‖u‖ := hbound
    _ ≤ a * (‖S.mkQL x‖ + δ / a) := mul_le_mul_of_nonneg_left hu'.le ha.le
    _ = _ := by rw [mul_add,mul_div_cancel₀ _ ha.ne']

/-- Uniform boundedness controls the remainder at arbitrarily high
levels. No uniform approximating matrix or bound on its cost is needed. -/
theorem newton_hit_quotient (M : ℕ → Submodule ℂ E)
    (hM : ∀ n, IsClosed (M n : Set E)) (X Y : ℕ → ℝ → E)
    {C B : ℝ} (hC : 0 < C) (hB : 0 ≤ B)
    (h0 : ∀ n, X n 0 ∈ M n) (h : ∀ n t, HasDerivAt (X n) (Y n t) t)
    (hBound : ∀ n t, ‖X n t‖ ≤ B)
    (hStep : ∀ n t, ∀ v ∈ M (n+1), ∃ w ∈ M n,
      ‖Y n t - w‖ ≤ C * ((n : ℝ) + 1) * ‖X (n + 1) t - v‖) :
    ∀ n t, X n t ∈ M n := by
  let : ∀ n, IsClosed (M n : Set E) := hM
  let Z (n : ℕ) := ((M n).mkQL).restrictScalars ℝ
  have hZ : ∀ n t, Z n (X n t) = 0 := by
    refine newton_hit_tower (E := fun n => E ⧸ M n)
      (X := fun n t => Z n (X n t)) (Y := fun n t => Z n (Y n t))
      hC hB (fun n => (Submodule.Quotient.mk_eq_zero (M n)).mpr (h0 n)) ?_ ?_ ?_
    · intro n t
      exact (Z n).hasFDerivAt.comp_hasDerivAt t (h n t)
    · exact fun n t => (Submodule.Quotient.norm_mk_le (M n) _).trans (hBound n t)
    · exact fun n t => hit_quotient_bound (M n) (M (n+1)) (X (n+1) t) (Y n t)
        (by positivity) (hStep n t)
  exact fun n t => (Submodule.Quotient.mk_eq_zero (M n)).mp (hZ n t)

end QG.Scalar.Laboratory
