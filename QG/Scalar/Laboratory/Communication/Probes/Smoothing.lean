import QG.ScalarModel.ResolvedStress
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! Fixed sampling windows for the two closed physical histories. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab

private def spatial : ContDiffBump (0 : Space3) :=
  ⟨1/4, 1/2, by norm_num, by norm_num⟩

private def temporal : ContDiffBump (0 : ℝ) :=
  ⟨1/4, 1/2, by norm_num, by norm_num⟩

private def oneSided : ContDiffBump (1/2 : ℝ) :=
  ⟨1/8, 1/4, by norm_num, by norm_num⟩

private theorem proper_support :
    tsupport (oneSided.normed volume) ⊆ Ioo 0 1 := by
  rw [oneSided.tsupport_normed_eq, Real.closedBall_eq_Icc]
  exact Icc_subset_Ioo (by norm_num [oneSided]) (by norm_num [oneSided])

/-- The field probes use centred normalized bumps. The proper clock uses a
positive-side shape when a forward half-cell fits and reflects it near the end. -/
def smoothing : Smoothing where
  u := (spatial.hasCompactSupport_normed (μ := volume)).toSchwartzMap spatial.contDiff_normed
  f := temporal.normed volume
  χ := oneSided.normed volume
  space := by
    refine ⟨zero_lt_one, spatial.hasCompactSupport_normed, ?_,
      spatial.nonneg_normed, spatial.integral_normed⟩
    change tsupport (spatial.normed volume) ⊆ Metric.ball 0 1
    rw [spatial.tsupport_normed_eq]
    exact Metric.closedBall_subset_ball (by norm_num [spatial])
  time := by
    refine ⟨fun _ => temporal.contDiff_normed, ?_, temporal.nonneg_normed, temporal.integral_normed⟩
    rw [temporal.tsupport_normed_eq, Real.closedBall_eq_Icc]
    exact Icc_subset_Ioo (by norm_num [temporal]) (by norm_num [temporal])
  proper := ⟨⟨fun _ => oneSided.contDiff_normed,
      proper_support.trans (Ioo_subset_Ioo (by norm_num) le_rfl),
      oneSided.nonneg_normed, oneSided.integral_normed⟩, proper_support⟩

end QG.Scalar.Measurements.Laboratory
