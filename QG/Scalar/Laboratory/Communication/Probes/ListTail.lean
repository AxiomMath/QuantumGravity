import QG.Scalar.Laboratory.Communication.Probes.ListControl

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral
open private wick_log_bound from QG.Scalar.Fields.SplitStress.LabSplitWickDom
open private removal_scalar_bound from QG.Boson.WeightedPair.Radial

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

theorem radialTail_integrable : Integrable radialTail := by
  have h := integrable_one_add_norm (E := Space3) (μ := volume) (r := 4)
    (by norm_num [Space3, finrank_euclideanSpace_fin])
  refine h.congr (Eventually.of_forall fun k => ?_)
  simp only [radialTail, Real.rpow_neg (by positivity : 0 ≤ 1 + ‖k‖), Real.rpow_ofNat, one_div]

theorem radialTail_mem : MemLp radialTail 2 volume := by
  apply (memLp_two_iff_integrable_sq radialTail_integrable.aestronglyMeasurable).2
  have hm : Measurable (fun k => radialTail k ^ 2) := by
    unfold radialTail
    fun_prop
  refine radialTail_integrable.mono' hm.aestronglyMeasurable (Eventually.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_of_le_one_right (radialTail_pos k).le (radialTail_le_one k)

theorem weightedTail_mem : MemLp weightedTail 2 volume := by
  exact (shellMajorant_mem 0).add radialTail_mem

theorem removal_logTail (k : Space3) :
    removalWeight k * logTail k ≤ 24 * weightedTail k := by
  by_cases hz : k = 0
  · subst k
    have hLog : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
    norm_num [removalWeight, logTail, weightedTail, radialTail, shellMajorant,
      Real.zero_rpow (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
    linarith
  have hr : 0 < ‖k‖ := norm_pos_iff.mpr hz
  by_cases hk : ‖k‖ ≤ 2
  · have hRem : removalWeight k ≤ 3 * ‖k‖ ^ (-1 / 2 : ℝ) := removal_scalar_bound hr hk
    have hOne : 1 ≤ 2 * ‖k‖ ^ (-1 / 2 : ℝ) := by
      unfold removalWeight at hRem
      linarith
    have hLog : 1 + Real.log (2 + 2 / ‖k‖) ≤ 8 * ‖k‖ ^ (-1 / 2 : ℝ) := by
      linarith [wick_log_bound hr hk]
    have hTail : logTail k ≤ 8 * ‖k‖ ^ (-1 / 2 : ℝ) :=
      (mul_le_mul_of_nonneg_right hLog (radialTail_pos k).le).trans
        (mul_le_of_le_one_right (by positivity) (radialTail_le_one k))
    calc
      _ ≤ (3 * ‖k‖ ^ (-1 / 2 : ℝ)) * (8 * ‖k‖ ^ (-1 / 2 : ℝ)) :=
        mul_le_mul hRem hTail (logTail_pos k).le (by positivity)
      _ = 24 * (‖k‖ ^ (-1 / 2 : ℝ) * ‖k‖ ^ (-1 / 2 : ℝ)) := by ring
      _ = 24 * shellMajorant 0 k := by
        rw [← Real.rpow_add hr, show (-1 / 2 : ℝ) + -1 / 2 = -1 by norm_num,
          Real.rpow_neg_one]
        simp [shellMajorant, hk, one_div]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (radialTail_pos k).le) (by norm_num)
  · have hOne : 1 ≤ ‖k‖ := by linarith [lt_of_not_ge hk]
    have hRem : removalWeight k ≤ 2 := by
      have hPow := Real.rpow_le_rpow_of_nonpos zero_lt_one hOne (by norm_num : (-1 / 2 : ℝ) ≤ 0)
      rw [Real.one_rpow] at hPow
      unfold removalWeight
      linarith
    have hRatio : 2 / ‖k‖ ≤ 1 := (div_le_one hr).mpr (lt_of_not_ge hk).le
    have hLog : 1 + Real.log (2 + 2 / ‖k‖) ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 + 2 / ‖k‖)]
    have hTail : logTail k ≤ 3 * radialTail k := mul_le_mul_of_nonneg_right hLog (radialTail_pos k).le
    calc
      _ ≤ 2 * (3 * radialTail k) := mul_le_mul hRem hTail (logTail_pos k).le (by norm_num)
      _ ≤ 24 * radialTail k := by linarith [(radialTail_pos k).le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (shellMajorant_nonneg 0 k)) (by norm_num)

end QG.Scalar.Measurements.Laboratory
