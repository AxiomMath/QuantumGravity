import QG.Scalar.Scattering.Shifts.HardShiftTransport
import QG.Scalar.Scattering.SoftLimits.Packets.SoftTensor

/-! The emitted tensor is in the physical marked screen and carries one
power of the hard energy uniformly at the collinear edge. -/

noncomputable section
open Set
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift
open QG.Scalar.Fields (transverse project_rank_one inner_transverse real_inner_sum)

open private norm_matrix_sq from QG.Scalar.Scattering.SoftLimits.Packets.SoftTensor
open private project_transverse from QG.Scalar.Scattering.Trees.Vertices.Projection

theorem hardShiftSoft_screen (k : Shell 3) (i : Fin 2) (hk : k 2 ≠ 0) :
    Screen (k 2) (fun a => (soft k i a : ℂ)) := by
  let l := unitDirection (k 2)
  let p := nominal k i
  let y := transverse l p.2
  let C := (p.1 - ⟪p.2,l⟫_ℝ)⁻¹
  have hn : 0 < ‖k 2‖ := norm_pos_iff.mpr hk
  have hq : k 2 = ‖k 2‖ • l := by
    rw [show l = ‖k 2‖⁻¹ • k 2 from rfl, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hl : l ≠ 0 := by
    intro h
    exact hk (by rw [hq, h, smul_zero])
  have hval (a b : Axis) :
      soft k i (tt a b) = C * (y a * y b - ‖y‖ ^ 2 / 2 * Project l a b) := by
    change C * TTproject l (Matrix.of fun a b => p.2 a * p.2 b) a b = _
    rw [project_rank_one l p.2 hl]
  have hsym (a b : Axis) : soft k i (tt a b) = soft k i (tt b a) := by
    rw [hval, hval, project_symm l a b, mul_comm (y a) (y b)]
  have htrace : ∑ a, soft k i (tt a a) = 0 := by
    have hY : ∑ a : Axis, y a * y a = ‖y‖ ^ 2 := by
      simp only [← pow_two, EuclideanSpace.real_norm_sq_eq]
    simp only [hval, ← Finset.mul_sum, Finset.sum_sub_distrib, hY, project_trace hl]
    ring
  have horth : ∑ a, l a * y a = 0 := by rw [← real_inner_sum]; exact inner_transverse l p.2 hl
  have htrans (b : Axis) : ∑ a, k 2 a * soft k i (tt a b) = 0 := by
    have hterm (a : Axis) : k 2 a * soft k i (tt a b) =
        (‖k 2‖ * C) * ((l a * y a) * y b - (‖y‖ ^ 2 / 2) * (l a * Project l a b)) := by
      rw [hval, congrArg (fun w : Space3 => w a) hq]
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    simp only [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
      horth, project_transverse hl, zero_mul, mul_zero, sub_zero]
  refine ⟨fun a b => congrArg Complex.ofReal (hsym a b), ?_, fun b => ?_⟩
  · change ∑ a, (soft k i (tt a a) : ℂ) = 0
    exact_mod_cast htrace
  · change ∑ a, (k 2 a : ℂ) * (soft k i (tt a b) : ℂ) = 0
    exact_mod_cast htrans b

theorem hardShiftSoft_le (k : Shell 3) (i : Fin 2) (hk : massShell k)
    (hn : ‖direction k‖ = 1) (a : Component) :
    |soft k i a| ≤ 2 * energy k := by
  have hP := future_total_of_massShell hk
  let P := total k
  let n : Angle := ⟨direction k, mem_sphere_zero_iff_norm.mpr hn⟩
  have hN (j : Fin 2) : (nominal k j).1 = ‖boostedRestPair P n j‖ := by
    change (boostTo P (restLeg P n.val j)).1 = _
    rw [hardShiftRestLeg_eq_nullVec P hP]
    exact boostTo_null_energy P hP _
  have hE : energy k = ∑ j : Fin 2, ‖boostedRestPair P n j‖ := by
    have h := congrArg Prod.fst (total_boostedRestPair P hP n)
    change P.1 = _
    simpa only [total, Prod.fst_sum, nullVec] using h.symm
  have hp : (nominal k i).1 ≤ energy k := by
    rw [hN, hE]
    exact Finset.single_le_sum (fun j _ => norm_nonneg (boostedRestPair P n j)) (Finset.mem_univ i)
  have hnom : (nominal k i).1 = ‖(nominal k i).2‖ := by
    change (boostTo P (restLeg P n.val i)).1 = ‖(boostTo P (restLeg P n.val i)).2‖
    rw [hardShiftRestLeg_eq_nullVec P hP]
    exact boostTo_null_energy P hP _
  have hl : ‖unitDirection (k 2)‖ = 1 := by
    rw [unitDirection, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hk.1 2))]
  rcases a with ⟨u,v⟩ | ⟨⟩
  · let G := Tsoft (nominal k i) (unitDirection (k 2))
    have hcomp : |G u v| ≤ ‖G‖ := by
      apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
      rw [sq_abs, norm_matrix_sq]
      exact (Finset.single_le_sum (fun j _ => sq_nonneg (G u j)) (Finset.mem_univ v)).trans
        (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun r _ => sq_nonneg (G j r))
          (Finset.mem_univ u))
    exact (hcomp.trans (norm_Tsoft_le _ hnom _ hl)).trans (by linarith only [hp])
  · simp only [soft, abs_zero]
    exact mul_nonneg (by norm_num) ((norm_nonneg _).trans hP.le)

end QG.Scalar.Scattering
