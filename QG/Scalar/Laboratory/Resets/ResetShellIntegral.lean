import QG.Scalar.Laboratory.Resets.ResetShellWeight
import QG.Scalar.Laboratory.Controls.ScoreConstants
import QG.Boson.PlaneSquare.Geometry

/-! Weighted square-integral of the physical cut symbol over the two
outgoing legs at fixed incoming momentum. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private cutoff_scale from QG.Boson.DyadicBound

private theorem resetShell_radius (cut : ShearCut) (k : Shell 3) (hk : cut.weight k ≠ 0)
    (i j : Fin 3) :
    ‖k j‖ ≤ 2 * (‖k i‖ * Real.sqrt (Real.log (2 + 2 / ‖k i‖))) := by
  obtain ⟨r, hr, hup, hlo⟩ := cutoff_scale cut k hk
  have hr' : 0 < r := (by positivity : 0 < (2 : ℝ) ^ cut.first).trans_le hr
  have hi : 0 < ‖k i‖ := norm_pos_iff.mpr ((weight_small cut k hk).2 i)
  have hrc : r ≤ 2 / ‖k i‖ := (le_div_iff₀ hi).mpr (hup i)
  have hlog : Real.log (2 + r) ≤ Real.log (2 + 2 / ‖k i‖) :=
    Real.log_le_log (by positivity) (by linarith)
  calc
    ‖k j‖ ≤ 2 * (‖k i‖ * Real.sqrt (Real.log (2 + r))) := by
      apply (mul_le_mul_iff_right₀ hr').mp
      exact (hup j).trans (by linarith only [hlo i])
    _ ≤ _ := by gcongr

def resetCutRatio (cut : ShearCut) (k : Shell 3) : ℝ :=
  cut.weight k * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖)

theorem resetCutRatio_measurable (cut : ShearCut) : Measurable (resetCutRatio cut) :=
  ((measurable_weight cut).mul
    (Finset.measurable_fun_sum _ fun j _ => measurable_norm.comp (measurable_pi_apply j))).div
      ((Finset.measurable_fun_prod _ fun j _ => measurable_norm.comp (measurable_pi_apply j)).sqrt)

theorem firstLeg_plane_measurable (w : Space3) :
    Measurable (fun q : Space3 => planeTriple (w,q)) := by
  apply measurable_pi_iff.mpr
  intro i
  fin_cases i
  · exact measurable_const
  · exact measurable_id
  · change Measurable (fun q : Space3 => -w-q)
    fun_prop

/-- At fixed nonzero incoming momentum the squared cut ratio with an arbitrary
nonnegative scaled outgoing energy weight is integrable in Lebesgue measure.
The bound is uniform in the cutoff and retains the length in the weight. -/
theorem resetShell_outgoingWeighted (cut : ShearCut) {w : Space3} (hw : w ≠ 0)
    {L : ℝ} (hL : 0 ≤ L) (m : ℕ) :
    let a := ‖w‖
    let ell := Real.sqrt (Real.log (2 + 2 / a))
    let V := ((volume : Measure Space3) (Metric.closedBall 0 1)).toReal
    let f (q : Space3) := resetCutRatio cut (planeTriple (w,q)) ^ 2 *
      (1 + L * ‖q‖ + L * ‖-w-q‖) ^ (2*m)
    Integrable f ∧ (∫ q, f q) ≤ 576 * V * a ^ 2 * ell ^ 6 * (1 + 4 * L * a * ell) ^ (2*m) := by
  let a := ‖w‖
  let ell := Real.sqrt (Real.log (2 + 2 / a))
  let V := ((volume : Measure Space3) (Metric.closedBall 0 1)).toReal
  let B := Metric.closedBall (0 : Space3) (2 * a * ell)
  let C := (72 / a) * ell ^ 3 * (1 + 4 * L * a * ell) ^ (2*m)
  let f (q : Space3) := resetCutRatio cut (planeTriple (w,q)) ^ 2 *
    (1 + L * ‖q‖ + L * ‖-w-q‖) ^ (2*m)
  change Integrable f ∧ (∫ q, f q) ≤ 576 * V * a ^ 2 * ell ^ 6 * (1 + 4 * L * a * ell) ^ (2*m)
  have ha : 0 < a := norm_pos_iff.mpr hw
  have he : 0 ≤ ell := Real.sqrt_nonneg _
  have hC : 0 ≤ C := by positivity
  have hn (q : Space3) : 0 ≤ f q := by dsimp [f]; positivity
  have hle (q : Space3) : f q ≤ B.indicator (fun _ => C) q := by
    let k := planeTriple (w,q)
    by_cases h : cut.weight k = 0
    · have hz : resetCutRatio cut k = 0 := by simp [resetCutRatio, h]
      change resetCutRatio cut k ^ 2 * _ ≤ _
      rw [hz, zero_pow (by decide : 2 ≠ 0), zero_mul]
      exact Set.indicator_nonneg (fun _ _ => hC) q
    have hr₁ : ‖q‖ ≤ 2 * (a * ell) := resetShell_radius cut k h 0 1
    have hr₂ : ‖-w-q‖ ≤ 2 * (a * ell) := resetShell_radius cut k h 0 2
    have hq : q ∈ B := by
      apply mem_closedBall_zero_iff.mpr
      simpa only [mul_assoc] using hr₁
    rw [Set.indicator_of_mem hq]
    have hratio : resetCutRatio cut k ^ 2 ≤ (72 / a) * ell ^ 3 := resetShell_symbol_sq cut k h 0
    change resetCutRatio cut k ^ 2 * (1 + L * ‖q‖ + L * ‖-w-q‖) ^ (2*m) ≤ C
    have hscale : 1 + L * ‖q‖ + L * ‖-w-q‖ ≤ 1 + 4 * L * a * ell := by
      linarith [mul_le_mul_of_nonneg_left hr₁ hL, mul_le_mul_of_nonneg_left hr₂ hL]
    exact mul_le_mul hratio (pow_le_pow_left₀ (by positivity) hscale _)
      (by positivity) (by positivity)
  have hm : Measurable f := ((resetCutRatio_measurable cut).comp (firstLeg_plane_measurable w)).pow_const 2 |>.mul (by fun_prop)
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hfin : (volume : Measure Space3) B < ∞ := measure_closedBall_lt_top
  have hI : Integrable (B.indicator (fun _ => C)) := by
    exact (integrable_indicator_iff hB).2 (integrableOn_const hfin.ne)
  have hf := hI.mono' hm.aestronglyMeasurable (ae_of_all _ fun q => by
    rw [Real.norm_of_nonneg (hn q)]
    exact hle q)
  refine ⟨hf, (integral_mono hf hI hle).trans_eq ?_⟩
  rw [integral_indicator hB, setIntegral_const, smul_eq_mul]
  change ((volume : Measure Space3) B).toReal * C = _
  rw [show (volume : Measure Space3) B =
    ENNReal.ofReal ((2 * a * ell)^3) * volume (Metric.closedBall (0 : Space3) 1) from
    scoreClosedBall_volume (by positivity), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  change (2 * a * ell) ^ 3 * V * C = _
  dsimp only [C]
  field_simp
  ring

end QG.Scalar.Laboratory
