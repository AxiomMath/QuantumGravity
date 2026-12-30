import QG.Scalar.BlackHoles.Binding.Pressure.PressureExteriorReference

/-! Exterior reference comparison with arbitrary spectator entanglement. -/

noncomputable section

open NormedSpace
open scoped InnerProductSpace
open QG.ScalarModel QG.Witness
open QG.Scalar.Binding.PressureHardExterior
open QG.Scalar.Binding.PressureExteriorReference
open QG.Scalar.Binding.PressureFourierThreshold (ambientSpace)

namespace QG.Scalar.Binding.PressureReferenceSplit

open private pull_left_mul pull_left_exp pull_left_nonneg pull_left_mono from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardExterior
open private tensorGenerator_band_eq tensorGenerator_kills_power tensorGenerator_le_count
  tensorGenerator_nonneg inner_self_mono hardBand_oneBody_eq exterior_mul_interiorLegProjection
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureExteriorReference

variable {H K G : Hilbert}

/-- A sharp-band reference may be entangled with the other leg of the split.
Only the compression of the tapered generator on the accepted band is used. -/
theorem loss_of_compression (S : Split H K G) (D D₀ P Q : Op H) {l N : ℝ}
    (hl : 0 ≤ l) (hD : 0 ≤ D) (hD₀ : 0 ≤ D₀) (hN : D₀ ≤ N • (1 : Op H))
    (hP : IsSelfAdjoint P) (hComp : P * D * P = P * D₀ * P) (hKill : D₀ * Q = 0)
    (v w : G.E) (hv : S.left.pull P v = v) (hw : S.left.pull Q w = w) :
    0 ≤ (⟪v, (1 - S.left.pull (exp ((-l) • D))) v⟫_ℂ).re ∧
      (⟪v, (1 - S.left.pull (exp ((-l) • D))) v⟫_ℂ).re ≤ l * (N * ‖v - w‖ ^ 2) := by
  let X := S.left.pull P
  let Y := S.left.pull D
  let Y₀ := S.left.pull D₀
  have hX : X.adjoint = X := by
    change (S.left.pull P).adjoint = S.left.pull P
    rw [← pullAdjoint, hP.adjoint_eq]
  have hY₀ : IsSelfAdjoint Y₀ := (pull_left_nonneg S hD₀).isSelfAdjoint
  have hXY : X * Y * X = X * Y₀ * X := by
    simpa only [pull_left_mul] using congrArg S.left.pull hComp
  have hInner (A : Op G) : ⟪v, (X * A * X) v⟫_ℂ = ⟪v, A v⟫_ℂ := by
    simp only [mul_apply_eq_comp, show X v = v from hv]
    rw [← hX, ContinuousLinearMap.adjoint_inner_right, hv]
  have hEqual := congrArg (fun B : Op G => ⟪v, B v⟫_ℂ) hXY
  rw [hInner, hInner] at hEqual
  have hZero : Y₀ w = 0 := by
    have h := DFunLike.congr_fun (congrArg S.left.pull hKill) w
    simpa only [pull_left_mul, mul_apply_eq_comp, hw, map_zero, zero_apply] using h
  have hMoment : ⟪v - w, Y₀ (v - w)⟫_ℂ = ⟪v, Y₀ v⟫_ℂ := by
    rw [map_sub, hZero, sub_zero, inner_sub_left, ← ContinuousLinearMap.adjoint_inner_left Y₀ v w,
      hY₀.adjoint_eq, hZero, inner_zero_left, sub_zero]
  have hUpper : Y₀ ≤ N • (1 : Op G) := by
    simpa only [Y₀, ContinuousLinearMap.map_smul_of_tower, S.left.total] using pull_left_mono S hN
  have hBudget : (⟪v, Y v⟫_ℂ).re ≤ N * ‖v - w‖ ^ 2 := by
    rw [hEqual, ← hMoment]
    exact (inner_self_mono hUpper (v - w)).trans_eq (by
      rw [smul_apply, one_apply_eq_self, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
        ← RCLike.re_eq_complex_re, RCLike.re_ofReal_mul, inner_self_eq_norm_sq])
  have hExp := exponential_loss_le Y (pull_left_nonneg S hD) hl v
  rw [pull_left_exp, ContinuousLinearMap.map_smul_of_tower]
  exact ⟨hExp.1, hExp.2.trans (mul_le_mul_of_nonneg_left hBudget hl)⟩

/-- The literal scalar-band comparison for an arbitrary state of an ordered
hard count and any spectator Hilbert space. The comparison state lies in the
tensor power of the radius-four interior kernel. -/
theorem hardCount_loss (T : TensorModel ambientSpace) (n : ℕ)
    (S : Split (T.carrier n) K G) {R l : ℝ} (hR : 0 < R) (hl : 0 ≤ l) (v w : G.E)
    (hv : S.left.pull (tensorPower T (hardBandProjection R) n) v = v)
    (hw : S.left.pull (tensorPower T interiorLegProjection n) w = w) :
    let D := tensorGenerator T (oneBodyExterior R) n
    0 ≤ (⟪v, (1 - S.left.pull (exp ((-l) • D))) v⟫_ℂ).re ∧
      (⟪v, (1 - S.left.pull (exp ((-l) • D))) v⟫_ℂ).re ≤ l * (n * ‖v - w‖ ^ 2) := by
  let J := hardBandProjection_project R
  exact loss_of_compression S _ (tensorGenerator T exterior n) _ _ hl
    (tensorGenerator_nonneg T (oneBodyExterior_contraction R).1 n)
    (tensorGenerator_nonneg T exterior_contraction.1 n)
    (tensorGenerator_le_count T exterior_contraction.2 n)
    (tensorPower_project T J n).isSelfAdjoint
    (tensorGenerator_band_eq T J.isIdempotentElem.eq (hardBand_oneBody_eq hR) n)
    (tensorGenerator_kills_power T exterior_mul_interiorLegProjection n) v w hv hw

end QG.Scalar.Binding.PressureReferenceSplit
