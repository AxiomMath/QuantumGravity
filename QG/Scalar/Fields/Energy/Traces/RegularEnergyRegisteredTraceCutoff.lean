import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Group.Basic

/-! Sum the contracted Hessian terms before inserting the native energy cutoff. -/

noncomputable section

open ContinuousLinearMap

namespace QG.Scalar.Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite expansion of the contracted Hessian retains the sum of the
termwise value and derivative prices. -/
theorem registeredTrace_finite_sum {ι : Type*} (s : Finset ι) (I : ι → E → ℝ)
    (z : E) (L : ι → E →L[ℝ] ℝ) (a b : ι → ℝ)
    (hD : ∀ i ∈ s, HasFDerivAt (I i) (L i) z)
    (hA : ∀ i ∈ s, ‖I i z‖ ≤ a i) (hB : ∀ i ∈ s, ‖L i‖ ≤ b i) :
    HasFDerivAt (fun w => ∑ i ∈ s, I i w) (∑ i ∈ s, L i) z ∧
      ‖∑ i ∈ s, I i z‖ ≤ ∑ i ∈ s, a i ∧ ‖∑ i ∈ s, L i‖ ≤ ∑ i ∈ s, b i :=
  ⟨HasFDerivAt.fun_sum hD,
    (norm_sum_le _ _).trans (Finset.sum_le_sum hA),
    (norm_sum_le _ _).trans (Finset.sum_le_sum hB)⟩

/-- The translated Hessian term of `sp:I:eq:physical-trace-correction`, including
the factor `χ(tilde e)^2 / 2` and the outer `P⁺` in both value and derivative. -/
theorem registeredTrace_hessian_cutoff (Pplus : E →L[ℝ] E)
    (c T : E → ℝ) (z : E) (C L : E →L[ℝ] ℝ)
    (hC : HasFDerivAt c C (Pplus z)) (hL : HasFDerivAt T L (Pplus z)) :
    let v := Pplus z
    let J (w : E) := (c (Pplus w)) ^ 2 / 2 * T (Pplus w)
    ∃ D : E →L[ℝ] ℝ, HasFDerivAt J D z ∧
      (∀ h, D h = c v * C (Pplus h) * T v + c v ^ 2 / 2 * L (Pplus h)) ∧
      ‖D‖ ≤ (‖c v‖ * ‖C‖ * ‖T v‖ + ‖c v‖ ^ 2 / 2 * ‖L‖) * ‖Pplus‖ := by
  intro v J
  have hc := hC.comp z Pplus.hasFDerivAt
  have ht := hL.comp z Pplus.hasFDerivAt
  have h := ((hc.pow 2).mul_const ((2 : ℝ)⁻¹)).mul ht
  let D := (T v * c v) • C.comp Pplus + (c v ^ 2 / 2) • L.comp Pplus
  have hFormula (w : E) : D w = c v * C (Pplus w) * T v + c v ^ 2 / 2 * L (Pplus w) := by
    simp only [D, add_apply, smul_apply, comp_apply, smul_eq_mul]
    ring
  have hJ : HasFDerivAt J D z := by
    convert h using 1
    · funext w
      simp only [J, Pi.mul_apply, Function.comp_apply, div_eq_mul_inv]
    · ext w
      simp only [hFormula, Function.comp_apply, add_apply, smul_apply, comp_apply, smul_eq_mul,
        Nat.reduceSub, pow_one, two_nsmul, div_eq_mul_inv, v]
      ring
  refine ⟨D, hJ, hFormula, opNorm_le_bound _ (by positivity) fun w => ?_⟩
  rw [hFormula]
  calc
    _ ≤ ‖c v * C (Pplus w) * T v‖ + ‖c v ^ 2 / 2 * L (Pplus w)‖ := norm_add_le _ _
    _ ≤ ‖c v‖ * (‖C‖ * (‖Pplus‖ * ‖w‖)) * ‖T v‖ +
        ‖c v‖ ^ 2 / 2 * (‖L‖ * (‖Pplus‖ * ‖w‖)) := by
      rw [norm_mul, norm_mul, norm_mul, norm_div, norm_pow, Real.norm_ofNat]
      gcongr
      · exact (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Pplus.le_opNorm w) (norm_nonneg _))
      · exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Pplus.le_opNorm w) (norm_nonneg _))
    _ = _ := by ring

end QG.Scalar.Fields
