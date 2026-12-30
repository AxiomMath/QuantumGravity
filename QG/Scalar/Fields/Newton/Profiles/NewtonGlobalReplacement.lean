import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalIncident

/-! The two comparison columns inside each incident placement.
The interval-supported input and the detector-selected input are
projected to the same number range before the spatial tests. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering QG.Scalar.Laboratory
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 750000

/-- On the common cut the interval and detector errors can both be
paid before the cubic, without requiring these projections to commute. -/
theorem newton_global_replacement (c : Constants) (s : Schedule) {L : ℝ} (hL : 2 ≤ L)
    (j m : ℕ) (a : Bool) (d : ℝ) {R : Op completedHilbert}
    (hR : NewtonHitSelected (newtonGlobalBand c m j) 15 R)
    (x u y : completedHilbert.E) (hu : ‖u - R u‖ ≤ (L^8)⁻¹)
    (hy : ‖u - y‖ ≤ (L^10)⁻¹ * L^(1/4:ℝ)) :
    let n := ⌈L^4⌉₊
    let M := newtonHitPlacement c s j a d
    let V := M (R (newtonHitQ n u))
    let Y := M (newtonHitQ n y)
    ‖x - V‖ ≤ 4 * (L^8)⁻¹ →
      finiteCount (base c) n Y ∧ finiteCount (base c) n V ∧
      ‖x - Y‖ ≤ 5*(L^8)⁻¹*L ∧ ‖Y - V‖ ≤ 5*(L^8)⁻¹*L := by
  intro n M V Y hx
  have hOne : 1 ≤ L := one_le_two.trans hL
  have hL₀ := zero_lt_one.trans_le hOne
  let Q := newtonHitQ n
  have hMY : Q * M = M * Q := (newton_hit_residual_placements c s j n d a).2.1.symm.eq
  have hMQ : ‖M * Q‖ ≤ 1 := (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (newtonHitQ_le n)).trans
      (newton_hit_residual_placements c s j n d a).1)
  have hY : finiteCount (base c) n Y := by
    have h : Q * (M * Q) = M * Q := by
      rw [← mul_assoc, hMY, mul_assoc, show Q * Q = Q from (newtonHitQ_mul le_rfl).1]
    exact DFunLike.congr_fun h y
  have hV : finiteCount (base c) n V :=
    DFunLike.congr_fun ((hR.placement c s j n a).count d) u
  have hSmall : (L^10)⁻¹ * L^(1/4:ℝ) ≤ (L^8)⁻¹ := by
    have h₂ : L^(1/4:ℝ) ≤ L^2 := by
      simpa only [Real.rpow_natCast] using
        Real.rpow_le_rpow_of_exponent_le hOne (show (1/4:ℝ) ≤ (2:ℕ) by norm_num)
    exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (L^10)⁻¹)).trans_eq
      (by field_simp)
  have hClose : ‖Y-V‖ ≤ 2*(L^8)⁻¹ := by
    have hRQ : R (Q u) = Q (R u) := DFunLike.congr_fun (hR.count n).eq u
    calc
      _ = ‖(M * Q) (y - R u)‖ := by
        change ‖M (Q y) - M (R (Q u))‖ = ‖M (Q (y - R u))‖
        rw [hRQ, map_sub, map_sub]
      _ ≤ ‖y - R u‖ := ((M * Q).le_of_opNorm_le hMQ _).trans_eq (one_mul _)
      _ ≤ ‖y-u‖ + ‖u-R u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by rw [norm_sub_rev y, two_mul]; exact add_le_add (hy.trans hSmall) hu
  have hCost : 6*(L^8)⁻¹ ≤ 5*(L^8)⁻¹*L := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (show (6:ℝ) ≤ 5*L by linarith) (by positivity)
  refine ⟨hY,hV,?_,?_⟩
  · rw [norm_sub_rev Y] at hClose
    exact (norm_sub_le_norm_sub_add_norm_sub x V Y).trans
      ((add_le_add hx hClose).trans (by linarith only [hCost]))
  · exact hClose.trans ((mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 6)
      (by positivity)).trans hCost)

end QG.Scalar.Fields
