import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A radial L² bound inherited from almost-everywhere eventual envelopes. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

local notation "Radial" => Lp ℂ 2 (volume : Measure ℝ)

theorem stationWaveCurlLimit {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M)
    {x : Radial} {y : ℕ → Radial} (hy : Tendsto y atTop (𝓝 x))
    (hs : ∀ n, ∀ᵐ r ∂volume, r ∉ Ioc 0 b → y n r = 0)
    (h : ∀ᵐ r ∂volume, r ∈ Ioc 0 b → ∀ ε > (0:ℝ),
      ∀ᶠ n in atTop, ‖y n r‖ ≤ M + ε) :
    ‖x‖ ≤ Real.sqrt b * M := by
  obtain ⟨s, hsMono, hPoint⟩ := (tendstoInMeasure_of_tendsto_Lp hy).exists_seq_tendsto_ae
  let S := Ioc (0 : ℝ) b
  let g : ℝ → ℝ := S.indicator (fun _ => M)
  have hVol : (volume : Measure ℝ) S = ENNReal.ofReal b := by
    change (volume : Measure ℝ) (Ioc 0 b) = ENNReal.ofReal b
    rw [Real.volume_Ioc, sub_zero]
  have hg : MemLp g 2 volume :=
    memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet M
      (Or.inr (hVol.trans_ne ENNReal.ofReal_ne_top))
  have hBound : ∀ᵐ r ∂volume, ‖x r‖ ≤ ‖g r‖ := by
    filter_upwards [hPoint, ae_all_iff.mpr hs, h] with r hr hOutside hInside
    by_cases hrS : r ∈ S
    · rw [show g r = M from indicator_of_mem hrS _, Real.norm_of_nonneg hM]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      exact le_of_tendsto hr.norm (hsMono.tendsto_atTop.eventually (hInside hrS ε hε))
    · have hZero : x r = 0 :=
        tendsto_nhds_unique_of_eventuallyEq hr tendsto_const_nhds
          (Eventually.of_forall fun n => hOutside (s n) hrS)
      rw [hZero, norm_zero]
      exact norm_nonneg _
  have hNorm : ‖x‖ ≤ ‖hg.toLp g‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hBound, hg.coeFn_toLp] with r hr hgr
    rwa [hgr]
  refine hNorm.trans_eq ?_
  rw [Lp.norm_toLp]
  change (eLpNorm (S.indicator (fun _ : ℝ => M)) 2 volume).toReal = _
  rw [eLpNorm_indicator_const measurableSet_Ioc.nullMeasurableSet (by norm_num) (by norm_num),
    ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg hM, ← ENNReal.toReal_rpow,
    hVol, ENNReal.toReal_ofReal hb.le, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
  exact mul_comm _ _

end QG.Scalar.Measurements.Stations
