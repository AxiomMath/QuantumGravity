import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Differentiation with two moving profiles in Lebesgue L². -/

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace QG.Scalar.Fields

variable {Y E : Type*} [MeasurableSpace Y] (μ : Measure Y)
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private def tracePairProduct : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ →L[ℝ] Lp ℝ 1 μ :=
  (mul ℝ ℝ).holderL μ 2 2 1

private def tracePairIntegral : Lp ℝ 1 μ →L[ℝ] Lp ℝ ⊤ μ →L[ℝ] ℝ :=
  (mul ℝ ℝ).lpPairing μ 1 ⊤

theorem registeredTrace_mul_norm_le : ‖mul ℝ ℝ‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun r => ?_
  simp only [one_mul]
  refine opNorm_le_bound _ (norm_nonneg r) fun s => ?_
  change ‖r * s‖ ≤ ‖r‖ * ‖s‖
  exact (norm_mul r s).le

private theorem tracePairProduct_bound (f g : Lp ℝ 2 μ) :
    ‖tracePairProduct μ f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [tracePairProduct, holderL_apply_apply]
  refine (norm_holder_apply_apply_le _ _ _).trans ?_
  simpa only [one_mul] using
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right registeredTrace_mul_norm_le
      (norm_nonneg f)) (norm_nonneg g))

private theorem tracePairIntegral_bound (f : Lp ℝ 1 μ) (g : Lp ℝ ⊤ μ) :
    ‖tracePairIntegral μ f g‖ ≤ ‖f‖ * ‖g‖ := by
  let h := (mul ℝ ℝ).holder 1 f g
  change ‖L1.integralCLM' ℝ h‖ ≤ _
  refine ((L1.integralCLM' ℝ).le_opNorm h).trans ?_
  have hInt : ‖(L1.integralCLM' ℝ : Lp ℝ 1 μ →L[ℝ] ℝ)‖ ≤ 1 :=
    L1.norm_Integral_le_one
  refine (mul_le_mul_of_nonneg_right hInt (norm_nonneg h)).trans ?_
  rw [one_mul]
  refine (norm_holder_apply_apply_le _ _ _).trans ?_
  simpa only [one_mul] using
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right registeredTrace_mul_norm_le
      (norm_nonneg f)) (norm_nonneg g))

private theorem tracePair_integral_eq (f g : Lp ℝ 2 μ) (c : Lp ℝ ⊤ μ) :
    tracePairIntegral μ (tracePairProduct μ f g) c = ∫ y, f y * g y * c y ∂μ := by
  rw [tracePairIntegral, lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [coeFn_holder (r := 1) (mul ℝ ℝ) f g] with y hy
  change (tracePairProduct μ f g) y * c y = _
  exact congrArg (· * c y) hy

/-- Two square-integrable factors and one bounded factor give an integrable
spatial coefficient, with the product of their three Lebesgue norms. -/
theorem registeredTrace_pairIntegral_bound (f g : Lp ℝ 2 μ) (c : Lp ℝ ⊤ μ) :
    ‖∫ y, f y * g y * c y ∂μ‖ ≤ ‖f‖ * ‖g‖ * ‖c‖ := by
  rw [← tracePair_integral_eq]
  exact (tracePairIntegral_bound μ _ _).trans
    (mul_le_mul_of_nonneg_right (tracePairProduct_bound μ _ _) (norm_nonneg c))

theorem registeredTrace_pair_integrable (f g : Lp ℝ 2 μ) (c : Lp ℝ ⊤ μ) :
    Integrable (fun y => f y * g y * c y) μ := by
  let l := (mul ℝ ℝ).holder 1 (tracePairProduct μ f g) c
  have h := L1.integrable_coeFn l
  apply h.congr
  filter_upwards [coeFn_holder (r := 1) (mul ℝ ℝ) f g,
    coeFn_holder (r := 1) (mul ℝ ℝ) (tracePairProduct μ f g) c] with y hy hz
  change l y = _
  change l y = tracePairProduct μ f g y * c y at hz
  exact hz.trans (congrArg (· * c y) hy)

/-- Differentiate a term of the contracted Hessian. The coefficient carries
the bounded profiles, quotient derivative and covariance. The two moving
Lebesgue L² inputs cost precisely their linear Plancherel bounds. -/
theorem registeredTrace_pairIntegral_hasFDerivAt
    (f g : E →L[ℝ] Lp ℝ 2 μ) {c : E → Lp ℝ ⊤ μ} {D : E →L[ℝ] Lp ℝ ⊤ μ}
    (z : E) (hD : HasFDerivAt c D z) :
    let I (w : E) := ∫ y, f w y * g w y * c w y ∂μ
    ∃ L : E →L[ℝ] ℝ, HasFDerivAt I L z ∧
      (∀ h, L h = (∫ y, f h y * g z y * c z y ∂μ) +
        (∫ y, f z y * g h y * c z y ∂μ) + (∫ y, f z y * g z y * D h y ∂μ)) ∧
      ‖L‖ ≤ ‖f‖ * ‖g‖ * (2 * ‖z‖ * ‖c z‖ + ‖z‖ ^ 2 * ‖D‖) := by
  intro I
  let P := tracePairProduct μ
  let B := tracePairIntegral μ
  have hp (x y : Lp ℝ 2 μ) : ‖P x y‖ ≤ ‖x‖ * ‖y‖ := tracePairProduct_bound μ x y
  have hb (x : Lp ℝ 1 μ) (y : Lp ℝ ⊤ μ) : ‖B x y‖ ≤ ‖x‖ * ‖y‖ :=
    tracePairIntegral_bound μ x y
  have hP := ((P.hasFDerivAt.comp z f.hasFDerivAt).clm_apply g.hasFDerivAt)
  have h := ((B.hasFDerivAt.comp z hP).clm_apply hD)
  let L : E →L[ℝ] ℝ := (B (P (f z) (g z))).comp D +
    (B.comp ((P (f z)).comp g + (P.comp f).flip (g z))).flip (c z)
  have hL : HasFDerivAt I L z := by
    have hEq : I = fun w => B (P (f w) (g w)) (c w) :=
      funext fun w => (tracePair_integral_eq μ (f w) (g w) (c w)).symm
    rw [hEq]
    exact h
  have hVal (h : E) : L h = B (P (f h) (g z)) (c z) + B (P (f z) (g h)) (c z) +
      B (P (f z) (g z)) (D h) := by
    simp only [L, add_apply, flip_apply, comp_apply, map_add]
    abel
  refine ⟨L, hL, fun h => ?_, opNorm_le_bound _ (by positivity) fun h => ?_⟩
  · simpa only [B, P, tracePair_integral_eq] using hVal h
  · rw [hVal]
    calc
      _ ≤ ‖B (P (f h) (g z)) (c z)‖ + ‖B (P (f z) (g h)) (c z)‖ +
          ‖B (P (f z) (g z)) (D h)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ ((‖f‖ * ‖h‖) * (‖g‖ * ‖z‖)) * ‖c z‖ +
          ((‖f‖ * ‖z‖) * (‖g‖ * ‖h‖)) * ‖c z‖ +
          ((‖f‖ * ‖z‖) * (‖g‖ * ‖z‖)) * (‖D‖ * ‖h‖) := by
        refine add_le_add (add_le_add ((hb _ _).trans ?_) ((hb _ _).trans ?_)) ((hb _ _).trans ?_)
        · exact mul_le_mul_of_nonneg_right ((hp _ _).trans
            (mul_le_mul (f.le_opNorm _) (g.le_opNorm _) (norm_nonneg _) (by positivity))) (norm_nonneg _)
        · exact mul_le_mul_of_nonneg_right ((hp _ _).trans
            (mul_le_mul (f.le_opNorm _) (g.le_opNorm _) (norm_nonneg _) (by positivity))) (norm_nonneg _)
        · exact mul_le_mul ((hp _ _).trans (mul_le_mul (f.le_opNorm _) (g.le_opNorm _)
            (norm_nonneg _) (by positivity))) (D.le_opNorm _) (norm_nonneg _) (by positivity)
      _ = _ := by ring

end QG.Scalar.Fields
