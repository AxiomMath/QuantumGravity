import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedShell
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterLocalization
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

noncomputable section

open Filter MeasureTheory Real Set QG.ScalarModel
open scoped ContDiff InnerProductSpace Topology
open QG.Scalar.Evaporation.TerminalContractedShell QG.Scalar.Evaporation.TerminalOuterLocalization

namespace QG.Scalar.Laboratory

/-- Product Lebesgue measure on the two physical positions. -/
abbrev whiteWickPlaneVolume : Measure Plane := (volume : Measure Space3).prod volume

private def wickPairing : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  let left := ContinuousLinearMap.fst ℝ Space3 Space3
  let right := ContinuousLinearMap.snd ℝ Space3 Space3
  (innerSL ℝ).bilinearComp left left + (innerSL ℝ).bilinearComp right right

private theorem wickPairing_apply (x y : Plane) :
    wickPairing x y = ⟪x.1,y.1⟫_ℝ + ⟪x.2,y.2⟫_ℝ := rfl

/-- The product-plane Fourier transform with the frequency argument in the
Mathlib convention, using physical Lebesgue measure on both positions. -/
def whiteWickPlaneFourier (f : Plane → ℂ) : Plane → ℂ :=
  VectorFourier.fourierIntegral Real.fourierChar whiteWickPlaneVolume wickPairing.toLinearMap₁₂ f

theorem whiteWickPlaneFourier_apply (f : Plane → ℂ) (q : Plane) :
    whiteWickPlaneFourier f q =
      ∫ x : Plane, Real.fourierChar (- (⟪x.1,q.1⟫_ℝ + ⟪x.2,q.2⟫_ℝ)) • f x ∂whiteWickPlaneVolume := rfl

private theorem wickDirection_inner (x : Space3) : ⟪direction x, x⟫_ℝ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx, direction]
  · rw [direction, real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two,
      ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_mul]

private theorem wickDirection_norm_le (x : Space3) : ‖direction x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx, direction]
  · exact (direction_norm hx).le

/-- Independent radial Fourier prices from joint L¹ derivatives. The total
order is n+m and the estimate holds at zero momentum as well. -/
theorem whiteWickPlaneFourier_mul_pow_le (f : Plane → ℂ) (hf : ContDiff ℝ ∞ f)
    (n m : ℕ) (hI : ∀ j ≤ n+m, Integrable (iteratedFDeriv ℝ j f) whiteWickPlaneVolume) (q : Plane) :
    (2 * Real.pi * ‖q.1‖)^n * (2 * Real.pi * ‖q.2‖)^m * ‖whiteWickPlaneFourier f q‖ ≤
      ∫ x : Plane, ‖iteratedFDeriv ℝ (n+m) f x‖ ∂whiteWickPlaneVolume := by
  let u : Plane := (direction q.1, 0)
  let v : Plane := (0, direction q.2)
  let w : Fin (n+m) → Plane := Fin.addCases (fun _ => u) (fun _ => v)
  have hwu : ‖u‖ ≤ 1 := by
    simp [u, Prod.norm_def, wickDirection_norm_le]
  have hwv : ‖v‖ ≤ 1 := by
    simp [v, Prod.norm_def, wickDirection_norm_le]
  have hw (i : Fin (n+m)) : ‖w i‖ ≤ 1 := Fin.addCases (fun j => by simpa [w] using hwu)
    (fun j => by simpa [w] using hwv) i
  have hProd (x : Plane) :
      ‖iteratedFDeriv ℝ (n+m) f x w‖ ≤ ‖iteratedFDeriv ℝ (n+m) f x‖ := by
    refine ((iteratedFDeriv ℝ (n+m) f x).le_opNorm w).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun i _ => hw i))
  have he := congrFun
    (VectorFourier.fourierIntegral_iteratedFDeriv wickPairing
      (hf.of_le (by simp : ((n+m : ℕ) : ℕ∞ω) ≤ ∞))
      (fun j hj => hI j (by exact_mod_cast hj))
      (n := n+m) (N := ((n+m : ℕ) : ℕ∞)) (μ := whiteWickPlaneVolume) le_rfl) q
  have hew := congrArg (fun A : Plane [×(n+m)]→L[ℝ] ℂ => A w) he
  simp only [Real.fourierIntegral_continuousMultilinearMap_apply'
    (hI (n+m) le_rfl), VectorFourier.fourierPowSMulRight_apply,
    neg_apply, ContinuousLinearMap.flip_apply] at hew
  have hLw : (∏ i, -(wickPairing (w i)) q) = (-‖q.1‖)^n * (-‖q.2‖)^m := by
    rw [Fin.prod_univ_add]
    simp [w, u, v, wickPairing_apply, wickDirection_inner]
  have hNorm : ‖(-(2 * (Real.pi : ℂ) * Complex.I)) ^ (n+m)‖ = (2*Real.pi)^(n+m) := by
    simp [abs_of_nonneg Real.pi_pos.le]
  have hEq : ‖whiteWickPlaneFourier (fun x => iteratedFDeriv ℝ (n+m) f x w) q‖ =
      (2 * Real.pi * ‖q.1‖)^n * (2 * Real.pi * ‖q.2‖)^m *
        ‖whiteWickPlaneFourier f q‖ := by
    unfold whiteWickPlaneFourier
    rw [hew, hLw, norm_smul, hNorm, norm_smul, norm_mul, norm_pow, norm_pow,
      norm_neg, norm_neg, Real.norm_of_nonneg (norm_nonneg q.1),
      Real.norm_of_nonneg (norm_nonneg q.2), pow_add, mul_pow, mul_pow]
    ring
  rw [← hEq]
  refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans ?_
  have hD := hI (n+m) le_rfl
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hD.norm
  exact ae_of_all _ hProd

end QG.Scalar.Laboratory
