import QG.Boson.DyadicBound

/-! Radial comparison for two removal weights on the finite momentum plane. -/

noncomputable section
open Filter MeasureTheory
namespace QG.Boson
open ScalarModel

/-- The weight of one removed output leg. -/
def removalWeight (k : Space3) : ℝ := 1 + ‖k‖ ^ (-1 / 2 : ℝ)

theorem measurable_removalWeight : Measurable removalWeight := by
  unfold removalWeight
  fun_prop

theorem removalWeight_nonneg (k : Space3) : 0 ≤ removalWeight k := by
  unfold removalWeight
  positivity

namespace WeightedPair

def radialPair (x : Space3) : ℝ :=
  if ‖x‖ ≤ 2 then ‖x‖ ^ (-5 / 4 : ℝ) else 0

theorem radialPair_nonneg (x : Space3) : 0 ≤ radialPair x := by
  unfold radialPair
  split_ifs <;> positivity

private theorem radialPair_measurable : Measurable radialPair := by
  unfold radialPair
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const) (by fun_prop) measurable_const

theorem radialPair_mem : MemLp radialPair 2 volume := by
  apply (memLp_two_iff_integrable_sq (radialPair_measurable.aestronglyMeasurable)).mpr
  let g (x : Space3) := radialPair x ^ 2
  have hg : AEStronglyMeasurable g volume :=
    (radialPair_measurable.pow_const 2).aestronglyMeasurable
  have hball : IntegrableOn g (Metric.ball 0 3) volume := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 5 / 2)
      (by norm_num) (by norm_num) _ hg
    refine Eventually.of_forall fun x => ?_
    rw [show ‖g x‖ = g x from Real.norm_of_nonneg (sq_nonneg _), one_mul]
    unfold g radialPair
    split_ifs
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    · norm_num
      positivity
  have hi : (Metric.ball (0 : Space3) 3).indicator g = g := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : Space3) 3
    · exact Set.indicator_of_mem hx g
    · have hn : ¬ ‖x‖ ≤ 2 := fun hb =>
        hx (mem_ball_zero_iff.mpr (hb.trans_lt (by norm_num)))
      simp [Set.indicator_of_notMem hx, g, radialPair, hn]
  change Integrable g volume
  rw [← hi]
  exact hball.integrable_indicator Metric.isOpen_ball.measurableSet

theorem shellMajorant_support {C : ℝ} {n : ℕ} {t : ℂ} {k : Space3}
    (ht : t ≠ 0) (h : ‖t‖ ≤ C * shellMajorant n k) :
    0 < ‖k‖ ∧ ‖k‖ ≤ 2 ∧ ‖t‖ ≤ C / ‖k‖ := by
  have htn := norm_pos_iff.mpr ht
  have hcut : ‖k‖ ≤ 2 / (2 : ℝ) ^ n := by
    by_contra hne
    exact htn.not_ge (by simpa [shellMajorant, hne] using h)
  have hnz : ‖k‖ ≠ 0 := by
    intro hz
    exact htn.not_ge (by simpa [shellMajorant, hcut, hz] using h)
  refine ⟨(norm_nonneg _).lt_of_ne' hnz, hcut.trans ?_, ?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)).2
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]
  · simpa only [shellMajorant, ite_eq_left hcut, mul_one_div] using h

private theorem rpow_neg_lower (z : ℝ) (hz : -1 ≤ z) : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ z := by
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hz
  simpa only [Real.rpow_neg_one, one_div] using h

private theorem removal_scalar_bound {r : ℝ} (hr : 0 < r) (hr₂ : r ≤ 2) :
    1 + r ^ (-1 / 2 : ℝ) ≤ 3 * r ^ (-1 / 2 : ℝ) := by
  have h := Real.rpow_le_rpow_of_nonpos hr hr₂ (show (-1 / 2 : ℝ) ≤ 0 by norm_num)
  have hlo := (rpow_neg_lower (-1 / 2) (by norm_num)).trans h
  linarith

/-- The smaller output carries the square-integrable power, and the input
carries the remaining power absorbed by the degree-zero label weight. -/
theorem ordered_radius_bound {C r s t L : ℝ} (hC : 0 ≤ C)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hrs : r ≤ s) (hs₂ : s ≤ 2)
    (hts : t ≤ 2 * s) (hL : L ≤ C / s) :
    L * (1 + r ^ (-1 / 2 : ℝ)) * (1 + s ^ (-1 / 2 : ℝ)) ≤
      (18 * C) * r ^ (-5 / 4 : ℝ) * t ^ (-3 / 4 : ℝ) := by
  have hsmall : s ^ (-3 / 4 : ℝ) ≤ r ^ (-3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hr hrs (by norm_num)
  have hlarge : s ^ (-3 / 4 : ℝ) ≤ 2 * t ^ (-3 / 4 : ℝ) := by
    have hh := Real.rpow_le_rpow_of_nonpos ht hts (show (-3 / 4 : ℝ) ≤ 0 by norm_num)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs.le] at hh
    have hhalf := (mul_le_mul_of_nonneg_right (rpow_neg_lower (-3 / 4) (by norm_num))
      (Real.rpow_nonneg hs.le _)).trans hh
    linarith
  calc
    _ ≤ C / s * (3 * r ^ (-1 / 2 : ℝ)) * (3 * s ^ (-1 / 2 : ℝ)) := by
      exact mul_le_mul
        (mul_le_mul hL (removal_scalar_bound hr (hrs.trans hs₂)) (by positivity) (by positivity))
        (removal_scalar_bound hs hs₂) (by positivity) (by positivity)
    _ = (9 * C) * (r ^ (-1 / 2 : ℝ) * (s ^ (-3 / 4 : ℝ) * s ^ (-3 / 4 : ℝ))) := by
      rw [← Real.rpow_add hs, show (-3 / 4 : ℝ) + -3 / 4 = -1 + -1 / 2 by norm_num,
        Real.rpow_add hs, Real.rpow_neg_one]
      ring
    _ ≤ (9 * C) * (r ^ (-1 / 2 : ℝ) * (r ^ (-3 / 4 : ℝ) * (2 * t ^ (-3 / 4 : ℝ)))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul hsmall hlarge (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hr.le _))
        (Real.rpow_nonneg hr.le _)) (by positivity)
    _ = _ := by
      rw [show (-5 / 4 : ℝ) = -1 / 2 + -3 / 4 by norm_num, Real.rpow_add hr]
      ring

end WeightedPair
end QG.Boson
