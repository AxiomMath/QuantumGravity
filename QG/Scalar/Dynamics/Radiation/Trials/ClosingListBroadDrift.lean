import QG.ScalarModel.WordArray
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Module

/-! The contact error in the drift residual and its integrated price. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open QG.ScalarModel

set_option autoImplicit false

theorem broad_contact_drift {H : Hilbert} (S U : Unitary H H)
    {κ α β d ε : ℝ} {x z p q v v' y : H.E}
    (h : ‖x - U (S.symm z) - U p‖ ≤ ε)
    (hd : v' = (Complex.I * (κ : ℂ)) • (S.symm z + q))
    (hLine : κ • (p - q) = y + α • v) (hPhase : β = α - d) :
    ‖v' + Complex.I • (y + d • v) + (Complex.I * (β : ℂ)) • v -
      (Complex.I * (κ : ℂ)) • U.symm x‖ ≤ |κ| * ε := by
  have hLine' : (κ : ℂ) • (p - q) = y + (α : ℂ) • v := by
    simpa only [Complex.coe_smul] using hLine
  have hy : y = (κ : ℂ) • (p - q) - (α : ℂ) • v :=
    eq_sub_iff_add_eq.mpr hLine'.symm
  have hResidual :
      v' + Complex.I • (y + d • v) + (Complex.I * (β : ℂ)) • v -
        (Complex.I * (κ : ℂ)) • U.symm x =
          (Complex.I * (κ : ℂ)) • (S.symm z + p - U.symm x) := by
    rw [hd, hPhase, hy, Complex.ofReal_sub, ← Complex.coe_smul d]
    module
  have hNorm : ‖S.symm z + p - U.symm x‖ = ‖x - U (S.symm z) - U p‖ := by
    rw [norm_sub_rev, ← U.norm_map, map_sub, map_add, U.apply_symm_apply, sub_add_eq_sub_sub]
  rw [hResidual, norm_smul, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, one_mul, hNorm]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem broad_drift_price (t κ : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ L : ℝ in atTop, ∀ {R D : ℝ}, 0 ≤ R → 0 ≤ D →
      |t| * (|κ| * (2 * (L^(-93/100 : ℝ) * R^(3/2 : ℝ) * (L^(ξ/2) * D)))) ≤
        L^(-93/100 + ξ : ℝ) * R^(3/2 : ℝ) * D := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (half_pos hξ)).eventually_ge_atTop (2 * |t| * |κ|)]
    with L hL hGrow
  intro R D hR hD
  let B := L^(-93/100 : ℝ) * R^(3/2 : ℝ) * D
  have hPos : 0 < L := zero_lt_one.trans_le hL
  calc
    _ = (2 * |t| * |κ|) * (L^(ξ/2) * B) := by dsimp only [B]; ring
    _ ≤ L^(ξ/2) * (L^(ξ/2) * B) :=
      mul_le_mul_of_nonneg_right hGrow (by positivity)
    _ = (L^(-93/100 : ℝ) * (L^(ξ/2) * L^(ξ/2))) * R^(3/2 : ℝ) * D := by
      dsimp only [B]
      ring
    _ = _ := by rw [← Real.rpow_add hPos, add_halves, ← Real.rpow_add hPos]

end QG.Scalar.Dynamics.Radiation
