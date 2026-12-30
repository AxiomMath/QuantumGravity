import QG.ScalarModel.Observables
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Integrating the moving unit-ball test over its centre. -/

noncomputable section

open Set Metric MeasureTheory
open QG.ScalarModel (Space3)

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWaveBallIntegral (f : Space3 → ℝ) (hf : Integrable f) :
    let g := fun y : Space3 => ∫ k in closedBall y 1, f k
    Integrable g ∧ ∫ y, g y = volume.real (closedBall (0:Space3) 1) * ∫ k, f k := by
  let D : Set (Space3 × Space3) := {p | dist p.2 p.1 ≤ 1}
  let F : Space3 × Space3 → ℝ := D.indicator (fun p => f p.2)
  let μ : Measure Space3 := volume
  let V := μ.real (closedBall 0 1)
  have hD : MeasurableSet D :=
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have hMeas : AEStronglyMeasurable F (μ.prod μ) := hf.aestronglyMeasurable.comp_snd.indicator hD
  have hSection (k : Space3) :
      (fun y => F (y,k)) = (closedBall k 1).indicator (fun _ => f k) := by
    funext y
    have hMem : (y,k) ∈ D ↔ y ∈ closedBall k 1 := by
      change dist k y ≤ 1 ↔ dist y k ≤ 1
      rw [dist_comm k y]
    by_cases hy : y ∈ closedBall k 1
    · simp only [F, indicator_of_mem (hMem.mpr hy), indicator_of_mem hy]
    · simp only [F, indicator_of_notMem (fun h => hy (hMem.mp h)), indicator_of_notMem hy]
  have hConst (k : Space3) (a : ℝ) :
      (∫ y, (closedBall k 1).indicator (fun _ => a) y ∂μ) = V * a := by
    rw [integral_indicator measurableSet_closedBall, setIntegral_const,
      Measure.addHaar_real_closedBall_center, smul_eq_mul]
  have hNorm (k : Space3) : (∫ y, ‖F (y,k)‖ ∂μ) = V * ‖f k‖ := by
    change (∫ y, ‖(fun z => F (z,k)) y‖ ∂μ) = _
    rw [hSection k]
    simp_rw [norm_indicator_eq_indicator_norm]
    exact hConst k ‖f k‖
  have hF : Integrable F (μ.prod μ) := by
    refine (integrable_prod_iff' hMeas).mpr ⟨ae_of_all _ fun k => ?_, ?_⟩
    · rw [hSection k, integrable_indicator_iff measurableSet_closedBall]
      exact integrableOn_const measure_closedBall_lt_top.ne
    · simpa only [hNorm] using hf.norm.const_mul V
  have hKernel (y : Space3) : (∫ k, F (y,k) ∂μ) = ∫ k in closedBall y 1, f k := by
    rw [← integral_indicator measurableSet_closedBall]
    exact integral_congr_ae (ae_of_all _ fun k => rfl)
  dsimp only
  refine ⟨?_, ?_⟩
  · simpa only [hKernel] using hF.integral_prod_left
  · calc
      _ = ∫ y, ∫ k, F (y,k) ∂μ ∂μ := by simp only [hKernel, μ]
      _ = ∫ k, ∫ y, F (y,k) ∂μ ∂μ := integral_integral_swap hF
      _ = _ := by
        simp_rw [hSection, hConst]
        exact integral_const_mul V f

end QG.Scalar.Measurements.Stations
