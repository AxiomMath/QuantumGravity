import QG.Scalar.Fields.Flight.Columns.FlightFrameMoment
import QG.Scalar.Fields.Flight.Columns.FlightFrameOffset

/-! A single translated unit ball provides uniform weighted slot moments. -/

noncomputable section

open Filter MeasureTheory Metric

namespace QG.Scalar.Measurements.Stations

open ScalarModel Fields QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

theorem stationWaveBallMoment (y : Space3) :
    ∃ l ≥ (2:ℝ), l^2 = max 4 ‖y‖ ∧ ∃ p : Space3, ‖p‖ = 1 ∧
      (∀ k ∈ closedBall y 1, ‖k - l^2 • p‖ ≤ 9) ∧
      ∀ f : FourierLp, (∀ᵐ k ∂volume, f k ≠ 0 → k ∈ closedBall y 1) →
      ∀ m : ℕ, FlightFrameMoment l p m f (6^m * ‖f‖) := by
  let l := Real.sqrt (max 4 ‖y‖)
  have hl : 2 ≤ l := by
    calc
      (2 : ℝ) = Real.sqrt 4 := by norm_num
      _ ≤ l := Real.sqrt_le_sqrt (le_max_left _ _)
  have hlSq : l^2 = max 4 ‖y‖ :=
    Real.sq_sqrt ((by norm_num : (0:ℝ) ≤ 4).trans (le_max_left _ _))
  have hNear {k : Space3} (hk : k ∈ closedBall y 1) : ‖k - y‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hk
  obtain ⟨p, hp, hBall⟩ :
      ∃ p : Space3, ‖p‖ = 1 ∧ ∀ k ∈ closedBall y 1, ‖k - l^2 • p‖ ≤ 9 := by
    by_cases hy : ‖y‖ ≤ 4
    · let p : Space3 := axis 0
      have hp : ‖p‖ = 1 := by simp [p, axis, PiLp.norm_single]
      have hCenter : ‖l^2 • p‖ = 4 := by
        rw [hlSq, max_eq_left hy, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4),
          hp, mul_one]
      refine ⟨p, hp, fun k hk => ?_⟩
      have hNorm : ‖k‖ ≤ 5 := by
        calc
          ‖k‖ = ‖k - y + y‖ := by rw [sub_add_cancel]
          _ ≤ ‖k - y‖ + ‖y‖ := norm_add_le _ _
          _ ≤ 5 := by linarith [hNear hk]
      exact (norm_sub_le _ _).trans (by linarith)
    · have hy' : 4 < ‖y‖ := lt_of_not_ge hy
      have hy0 : 0 < ‖y‖ := (by norm_num : (0:ℝ) < 4).trans hy'
      let p : Space3 := ‖y‖⁻¹ • y
      have hp : ‖p‖ = 1 := by
        dsimp only [p]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy0.le), inv_mul_cancel₀ hy0.ne']
      have hCenter : l^2 • p = y := by
        dsimp only [p]
        rw [hlSq, max_eq_right hy'.le, smul_smul, mul_inv_cancel₀ hy0.ne', one_smul]
      refine ⟨p, hp, fun k hk => ?_⟩
      rw [hCenter]
      exact (hNear hk).trans (by norm_num)
  have hl0 : 0 < l := (by norm_num : (0:ℝ) < 2).trans_le hl
  have hInv : l⁻¹ ≤ (1/2 : ℝ) := by
    simpa only [one_div] using (inv_le_inv₀ hl0 (by norm_num : (0:ℝ) < 2)).2 hl
  have hOffset (k : Space3) (hk : k ∈ closedBall y 1) : flightFrameOffset l p k ≤ 6 := by
    rw [flightFrameOffset, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hl0.le)]
    have h := mul_le_mul hInv (hBall k hk) (norm_nonneg _) (by norm_num)
    linarith
  refine ⟨l, hl, hlSq, p, hp, hBall, ?_⟩
  intro f hf m
  let v (k : Space3) := (flightFrameOffset l p k)^m • f k
  have hOffsetCont : Continuous (flightFrameOffset l p) :=
    continuous_const.add ((continuous_id.sub continuous_const).const_smul l⁻¹).norm
  have hv : AEStronglyMeasurable v volume :=
    (hOffsetCont.pow m).aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)
  have hScale : 0 ≤ (6:ℝ)^m := by positivity
  let g : Space3 → ℂ := (6:ℝ)^m • (⇑f)
  have hg : MemLp g 2 volume := (Lp.memLp f).const_smul _
  have hDom : ∀ᵐ k ∂volume, ‖v k‖ ≤ ‖g k‖ := by
    filter_upwards [hf] with k hk
    change ‖(flightFrameOffset l p k)^m • f k‖ ≤ ‖(6:ℝ)^m • f k‖
    by_cases hfk : f k = 0
    · rw [hfk, smul_zero, smul_zero]
    · have hOff0 : 0 ≤ flightFrameOffset l p k := by unfold flightFrameOffset; positivity
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hOff0 _),
        Real.norm_of_nonneg hScale]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hOff0 (hOffset k (hk hfk)) m) (norm_nonneg _)
  refine ⟨hg.of_le hv hDom, ?_⟩
  change lpNorm v 2 volume ≤ _
  calc
    _ ≤ lpNorm g 2 volume := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hv hDom)
    _ = (6:ℝ)^m * ‖f‖ := by
      dsimp only [g]
      rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hScale, ← toReal_eLpNorm, ← Lp.norm_def]

end QG.Scalar.Measurements.Stations
