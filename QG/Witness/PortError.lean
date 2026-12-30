import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import QG.Witness.Ports

/-! Estimate the completed port in operator norm, including the
failure amplitude for a lossy comparison. No spectral gap at the
edge of the success effect is required. -/

noncomputable section
namespace QG.Witness
open ScalarModel Recognition

variable {H K : Hilbert} {A B : Op H} {L M : Between H K}

private theorem rootUpper (ha : 0 ≤ A) (hb : 0 ≤ B) :
    CFC.sqrt A - CFC.sqrt B ≤ Real.sqrt ‖A - B‖ • (1 : Op H) := by
  let r := Real.sqrt ‖A - B‖
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hn := IsSelfAdjoint.le_algebraMap_norm_self (A - B)
    (ha.isSelfAdjoint.sub hb.isSelfAdjoint)
  rw [Algebra.algebraMap_eq_smul_one] at hn
  have hx : 0 ≤ r • CFC.sqrt B := smul_nonneg hr (CFC.sqrt_nonneg _)
  have hs : A ≤ (CFC.sqrt B + r • (1 : Op H)) * (CFC.sqrt B + r • (1 : Op H)) := by
    rw [add_mul, mul_add, mul_add, CFC.sqrt_mul_sqrt_self _ hb, mul_smul_comm, mul_one,
      smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, smul_smul,
      show r * r = ‖A - B‖ from Real.mul_self_sqrt (norm_nonneg _)]
    exact (sub_le_iff_le_add'.mp hn).trans
      (add_le_add (le_add_of_nonneg_right hx) (le_add_of_nonneg_left hx))
  have hp : 0 ≤ CFC.sqrt B + r • (1 : Op H) :=
    add_nonneg (CFC.sqrt_nonneg _) (smul_nonneg hr zero_le_one)
  exact sub_le_iff_le_add'.mpr ((CFC.sqrt_le_sqrt _ _ hs).trans_eq (CFC.sqrt_mul_self _ hp))

theorem rootDifference (ha : 0 ≤ A) (hb : 0 ≤ B) :
    ‖CFC.sqrt A - CFC.sqrt B‖ ≤ Real.sqrt ‖A - B‖ := by
  have hl := rootUpper hb ha
  rw [norm_sub_rev B A] at hl
  have hl' : -(Real.sqrt ‖A - B‖ • (1 : Op H)) ≤ CFC.sqrt A - CFC.sqrt B := by
    rwa [neg_le,neg_sub]
  have h := IsSelfAdjoint.norm_le_max_of_le_of_le
    hl' (rootUpper ha hb)
    ((CFC.sqrt_nonneg _).isSelfAdjoint.sub (CFC.sqrt_nonneg _).isSelfAdjoint)
  rw [norm_neg,max_self] at h
  apply h.trans
  rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) ContinuousLinearMap.norm_id_le

theorem defectDifference (hl : ‖L‖ ≤ 1) (hm : ‖M‖ ≤ 1) :
    ‖defect L - defect M‖ ≤ Real.sqrt (2 * ‖L - M‖) := by
  apply (rootDifference (residualPositive hl) (residualPositive hm)).trans
  apply Real.sqrt_le_sqrt
  rw [sub_sub_sub_cancel_left,norm_sub_rev, two_mul]
  calc
    _ = ‖L.adjoint.comp (L - M) + (L - M).adjoint.comp M‖ := by
      rw [ContinuousLinearMap.comp_sub,map_sub,ContinuousLinearMap.sub_comp,sub_add_sub_cancel]
    _ ≤ _ := by
      apply norm_add_le_of_le
      · apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact mul_le_of_le_one_left (norm_nonneg _) hl
      apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_of_le_one_right (norm_nonneg _) hm

theorem completedError (hl : ‖L‖ ≤ 1) (hm : ‖M‖ ≤ 1) :
    ‖(portColumn L hl).toContinuousLinearMap - (portColumn M hm).toContinuousLinearMap‖ ≤
      ‖L - M‖ + Real.sqrt (2 * ‖L - M‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [add_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  change ‖portColumn L hl v - portColumn M hm v‖ ^ 2 ≤ _
  rw [portDifference]
  have hd : ‖defect L v - defect M v‖ ≤ Real.sqrt (2 * ‖L - M‖) * ‖v‖ :=
    ((defect L - defect M).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (defectDifference hl hm) (norm_nonneg _))
  have he : ‖L v - M v‖ ≤ ‖L - M‖ * ‖v‖ := (L - M).le_opNorm _
  apply (add_le_add (pow_le_pow_left₀ (norm_nonneg _) he 2)
    (pow_le_pow_left₀ (norm_nonneg _) hd 2)).trans
  rw [add_sq]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl

end QG.Witness
