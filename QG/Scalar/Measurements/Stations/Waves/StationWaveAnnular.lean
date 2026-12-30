import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Smooth radial tests supported away from the origin are dense in complex Lebesgue L². -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

def StationWaveAnnular (x : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ 0 ∉ tsupport f ∧ ⇑x =ᵐ[volume] f

theorem stationWaveAnnular_dense :
    Dense {x : Lp ℂ 2 (volume : Measure ℝ) | StationWaveAnnular x} := by
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  apply Dense.of_closure
  have hDense := Lp.dense_hasCompactSupport_contDiff (E := ℝ) (F := ℂ) (μ := volume)
    (p := 2) ENNReal.ofNat_ne_top
  refine hDense.mono ?_
  rintro x ⟨g, hx, hCompact, hSmooth⟩
  have hg : MemLp g 2 volume := hSmooth.continuous.memLp_of_hasCompactSupport hCompact
  have hxLp : hg.toLp g = x := Lp.ext (hg.coeFn_toLp.trans hx.symm)
  rw [← hxLp]
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let bump (n : ℕ) : ContDiffBump (0 : ℝ) := ⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩
  let f (n : ℕ) (y : ℝ) : ℂ := (1 - bump n y) • g y
  have hfSmooth (n : ℕ) : ContDiff ℝ ∞ (f n) :=
    (contDiff_const.sub (bump n).contDiff).smul hSmooth
  have hfCompact (n : ℕ) : HasCompactSupport (f n) :=
    hCompact.mono (Function.support_smul_subset_right (fun y => 1 - bump n y) g)
  have hf (n : ℕ) : MemLp (f n) 2 volume :=
    (hfSmooth n).continuous.memLp_of_hasCompactSupport (hfCompact n)
  obtain ⟨M, hM⟩ := hSmooth.continuous.bounded_above_of_compact_support hCompact
  have hBound (n : ℕ) :
      eLpNorm (f n - g) 2 volume ≤
        ‖M‖ₑ * ENNReal.ofReal (2 * r n) ^ (1 / (2 : ℝ)) := by
    let B := Metric.ball (0 : ℝ) (r n)
    calc
      _ ≤ eLpNorm (B.indicator (fun _ => M)) 2 volume := by
        refine eLpNorm_mono_real ((hf n).sub hg).aestronglyMeasurable fun y => ?_
        have hDiff : (f n - g) y = (-bump n y) • g y := by
          simp only [f, Pi.sub_apply, sub_smul, one_smul, neg_smul]
          abel
        rw [hDiff, norm_smul, norm_neg, Real.norm_of_nonneg (bump n).nonneg]
        by_cases hy : y ∈ B
        · rw [indicator_of_mem hy]
          exact (mul_le_mul_of_nonneg_right (bump n).le_one (norm_nonneg _)).trans
            (by simpa only [one_mul] using hM y)
        · have hZero : bump n y = 0 :=
            (bump n).zero_of_le_dist (le_of_not_gt (show ¬dist y 0 < r n from hy))
          simp [hZero, indicator_of_notMem hy]
      _ = _ := by
        rw [eLpNorm_indicator_const Metric.isOpen_ball.measurableSet.nullMeasurableSet
          (by norm_num) ENNReal.ofNat_ne_top]
        simp
  have hRadius : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hVolume : Tendsto (fun n => ENNReal.ofReal (2 * r n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hRadius.const_mul 2)
  have hPower := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).continuousAt.tendsto.comp hVolume
  have hError : Tendsto (fun n => eLpNorm (f n - g) 2 volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => zero_le) hBound
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : 0 < 1 / (2 : ℝ)),
      mul_zero] using ENNReal.Tendsto.const_mul (a := ‖M‖ₑ) hPower (Or.inr enorm_ne_top)
  refine mem_closure_of_tendsto ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).mpr hError)
    (Eventually.of_forall fun n => ?_)
  refine ⟨f n, hfSmooth n, hfCompact n, ?_, (hf n).coeFn_toLp⟩
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [(bump n).eventuallyEq_one] with y hy
  simp [f, hy]

end QG.Scalar.Measurements.Stations
