import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Norm

/-! The ordered two-slot expansion with the unchanged four real exterior probes. -/

noncomputable section

open ContinuousLinearMap
open scoped ContDiff

namespace QG.Scalar.Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The square of the complex probe power has exactly four real probe
factors in each summand. -/
theorem registeredTrace_probe_square {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    (∑ i, ‖a i‖ ^ 2) ^ 2 =
      ∑ i, ∑ j, ((a i).re * (a i).re * (a j).re * (a j).re +
        (a i).re * (a i).re * (a j).im * (a j).im +
        (a i).im * (a i).im * (a j).re * (a j).re +
        (a i).im * (a i).im * (a j).im * (a j).im) := by
  rw [pow_two, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The two slots differentiate either distinct factors or the same factor.
Every repeated derivative on a linear exterior probe vanishes. -/
theorem registeredTrace_product_hessian {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i)) (z u v : E) :
    fderiv ℝ (fderiv ℝ (fun w => ∏ i ∈ s, f i w)) z v u =
      ∑ i ∈ s, ((∏ k ∈ s.erase i, f k z) * fderiv ℝ (fderiv ℝ (f i)) z v u +
        ∑ j ∈ s.erase i, (∏ k ∈ (s.erase i).erase j, f k z) *
          fderiv ℝ (f j) z v * fderiv ℝ (f i) z u) := by
  let g (w : E) := ∏ i ∈ s, f i w
  let h (i : ι) (w : E) := ∏ j ∈ s.erase i, f j w
  have h₁ (w : E) : fderiv ℝ g w u = ∑ i ∈ s, h i w * fderiv ℝ (f i) w u := by
    have he := fderiv_finsetProd (u := s) (x := w) (g := f)
      (fun i _ => (hf i).differentiable (by decide) w)
    exact (congrArg (fun L : E →L[ℝ] ℝ => L u) he).trans (by
      simp only [h, sum_apply, smul_apply, smul_eq_mul])
  have hC : ContDiff ℝ 2 g := by
    exact contDiff_prod (t := s) fun i _ => hf i
  have hF (i : ι) : HasFDerivAt (fderiv ℝ (f i)) (fderiv ℝ (fderiv ℝ (f i)) z) z :=
    (((hf i).fderiv_right (m := 1) (by decide)).differentiable (by decide) z).hasFDerivAt
  have hApp (i : ι) : HasFDerivAt (fun w => fderiv ℝ (f i) w u)
      ((fderiv ℝ (fderiv ℝ (f i)) z).flip u) z := by
    simpa only [comp_zero, zero_add] using (hF i).clm_apply (hasFDerivAt_const u z)
  have hP (i : ι) := HasFDerivAt.finsetProd (u := s.erase i)
    (g := f) (x := z) (fun j _ => ((hf j).differentiable (by decide) z).hasFDerivAt)
  have hS := HasFDerivAt.fun_sum (u := s) (fun i _ => (hP i).mul (hApp i))
  have hG : HasFDerivAt (fun w => fderiv ℝ g w u) ((fderiv ℝ (fderiv ℝ g) z).flip u) z := by
    have hd := ((hC.fderiv_right (m := 1) (by decide)).differentiable (by decide) z).hasFDerivAt
    simpa only [comp_zero, zero_add] using hd.clm_apply (hasFDerivAt_const u z)
  have hEq := funext h₁
  rw [hEq] at hG
  have he := hG.unique hS
  change ((fderiv ℝ (fderiv ℝ g) z).flip u) v = _
  rw [he]
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, flip_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- An allocation consuming at most two exterior probes always leaves two
available Plancherel profiles. -/
theorem registeredTrace_two_survivors (i j : Fin 4) :
    ∃ k l : Fin 4, k ≠ l ∧ k ∉ ({i, j} : Finset (Fin 4)) ∧ l ∉ ({i, j} : Finset (Fin 4)) := by
  revert i j
  decide

end QG.Scalar.Fields
