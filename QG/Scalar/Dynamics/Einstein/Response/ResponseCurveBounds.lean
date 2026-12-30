import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The strength derivatives needed for the short response. At each
fixed label order, the first derivative is bounded and each further
derivative costs at most one factor of the square root of the stage. -/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace QG.Scalar.Dynamics.Einstein

set_option autoImplicit false

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

structure ResponseCurveBound (G D : ℝ) (x : ℝ → E) (u : ℝ) : Prop where
  smooth : ContDiffAt ℝ 3 x u
  value : ‖x u‖ ≤ D * |u|
  first : ‖iteratedDeriv 1 x u‖ ≤ D
  second : ‖iteratedDeriv 2 x u‖ ≤ D * G
  third : ‖iteratedDeriv 3 x u‖ ≤ D * G^2

variable {G D K u : ℝ} {x y : ℝ → E}

theorem ResponseCurveBound.congr (h : ResponseCurveBound G D x u) (he : x =ᶠ[𝓝 u] y) :
    ResponseCurveBound G D y u := by
  refine ⟨h.smooth.congr_of_eventuallyEq he.symm, ?_, ?_, ?_, ?_⟩
  · rw [← he.eq_of_nhds]
    exact h.value
  · rw [← he.iteratedDeriv_eq 1]
    exact h.first
  · rw [← he.iteratedDeriv_eq 2]
    exact h.second
  · rw [← he.iteratedDeriv_eq 3]
    exact h.third

theorem response_linear_derivative (A : E →L[ℝ] F) (h : ContDiffAt ℝ 3 x u)
    {k : ℕ} (hk : k ≤ 3) :
    iteratedDeriv k (fun t => A (x t)) u = A (iteratedDeriv k x u) := by
  change iteratedDeriv k (A ∘ x) u = _
  have hk' : (k : ℕ∞ω) ≤ 3 := by exact_mod_cast hk
  rw [iteratedDeriv_eq_iteratedFDeriv,iteratedDeriv_eq_iteratedFDeriv,
    A.iteratedFDeriv_comp_left h hk',ContinuousLinearMap.compContinuousMultilinearMap_coe,
    Function.comp_apply]

theorem ResponseCurveBound.map (h : ResponseCurveBound G D x u)
    (A : E →L[ℝ] F) (hK : ∀ a, ‖A a‖ ≤ K * ‖a‖) (hk : 0 ≤ K) :
    ResponseCurveBound G (K*D) (fun t => A (x t)) u := by
  refine ⟨A.contDiff.contDiffAt.comp u h.smooth,?_,?_,?_,?_⟩
  · rw [mul_assoc]
    exact (hK _).trans (mul_le_mul_of_nonneg_left h.value hk)
  · rw [response_linear_derivative A h.smooth (by decide)]
    exact (hK _).trans (mul_le_mul_of_nonneg_left h.first hk)
  · rw [response_linear_derivative A h.smooth (by decide),mul_assoc]
    exact (hK _).trans (mul_le_mul_of_nonneg_left h.second hk)
  · rw [response_linear_derivative A h.smooth (by decide),mul_assoc]
    exact (hK _).trans (mul_le_mul_of_nonneg_left h.third hk)

theorem ResponseCurveBound.add (h : ResponseCurveBound G D x u) (g : ResponseCurveBound G K y u) :
    ResponseCurveBound G (D+K) (fun t => x t + y t) u := by
  refine ⟨h.smooth.add g.smooth,?_,?_,?_,?_⟩
  · rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add h.value g.value)
  · rw [iteratedDeriv_fun_add (h.smooth.of_le (by norm_num)) (g.smooth.of_le (by norm_num))]
    exact (norm_add_le _ _).trans (add_le_add h.first g.first)
  · rw [iteratedDeriv_fun_add (h.smooth.of_le (by norm_num)) (g.smooth.of_le (by norm_num)),add_mul]
    exact (norm_add_le _ _).trans (add_le_add h.second g.second)
  · rw [iteratedDeriv_fun_add h.smooth g.smooth,add_mul]
    exact (norm_add_le _ _).trans (add_le_add h.third g.third)

theorem response_line_bound (v : E) (hG : 0 ≤ G) (u : ℝ) :
    ResponseCurveBound G ‖v‖ (fun t : ℝ => t • v) u := by
  have hd : deriv (fun t : ℝ => t • v) = fun _ => v := by
    funext t
    simpa using ((hasDerivAt_id' t).smul_const v).deriv
  refine ⟨contDiffAt_id.smul contDiffAt_const,?_,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,mul_comm]
  · rw [iteratedDeriv_one,hd]
  · rw [iteratedDeriv_succ',hd,iteratedDeriv_succ',deriv_const',iteratedDeriv_fun_const_zero,norm_zero]
    positivity
  · rw [iteratedDeriv_succ',hd,iteratedDeriv_succ',deriv_const',iteratedDeriv_fun_const_zero,norm_zero]
    positivity

end QG.Scalar.Dynamics.Einstein
