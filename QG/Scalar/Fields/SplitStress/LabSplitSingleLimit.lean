import QG.Scalar.Fields.SplitStress.LabSplitSingleContraction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! Pointwise convergence and bounds for the contraction of one leg. -/

noncomputable section

open Filter MeasureTheory Metric
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- Integrating the partner momentum preserves pointwise convergence and gives
a measurable coefficient with a uniform order-`5/2` bound on the open leg. -/
theorem labSplitSingleLimit :
    ∃ C ≥ (0 : ℝ), ∀ {A : ℝ}, 0 ≤ A →
      ∀ {F : ℕ → Space3 × Space3 → ℂ} {G : Space3 × Space3 → ℂ},
        (∀ n, Measurable (F n)) →
        (∀ p, Tendsto (fun n => F n p) atTop (𝓝 (G p))) →
        (∀ n k l, F n (k, l) ≠ 0 →
          ‖k‖ ≤ 2 ∧
          ‖l‖ ≤ ‖k‖ * (2 * Real.sqrt (Real.log (2 + 2 / ‖k‖))) ∧
          ‖F n (k, l)‖ ≤ A * Real.log (2 + 2 / ‖k‖) * Real.sqrt ‖l‖) →
        let f := fun n k => ∫ l, F n (k, l)
        let g := fun k => ∫ l, G (k, l)
        (∀ n, Measurable (f n)) ∧
        (∀ k, Tendsto (fun n => f n k) atTop (𝓝 (g k))) ∧
        (∀ n k, ‖f n k‖ ≤ C * A * ‖k‖ ^ (5 / 2 : ℝ) ∧
          (2 < ‖k‖ → f n k = 0)) ∧
        (∀ n k, Integrable (fun l => F n (k, l)) volume) := by
  obtain ⟨C, hC, hPrice⟩ := labSplitSingleContraction
  refine ⟨C, hC, ?_⟩
  intro A hA F G hF hConv hSupport f g
  have hSlices (k : Space3) :
      Tendsto (fun n => f n k) atTop (𝓝 (g k)) ∧
      ∀ n, Integrable (fun l => F n (k, l)) volume := by
    let q := Real.log (2 + 2 / ‖k‖)
    let r := ‖k‖ * (2 * Real.sqrt q)
    let ball := closedBall (0 : Space3) r
    let M := A * q * Real.sqrt r
    let bound := ball.indicator (fun _ => M)
    have hq : 0 ≤ q := Real.log_nonneg
      (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg k)])
    have hInt : Integrable bound volume :=
      (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
    have hMeas (n : ℕ) : AEStronglyMeasurable (fun l => F n (k, l)) volume :=
      ((hF n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hDom (n : ℕ) : ∀ᵐ l ∂volume, ‖F n (k, l)‖ ≤ bound l := by
      refine ae_of_all _ fun l => ?_
      by_cases hz : F n (k, l) = 0
      · rw [hz, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => by dsimp only [M]; positivity) l
      · obtain ⟨_, hRadius, hValue⟩ := hSupport n k l hz
        have hMem : l ∈ ball := mem_closedBall_zero_iff.mpr hRadius
        rw [show bound l = M from Set.indicator_of_mem hMem _]
        exact hValue.trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hRadius) (mul_nonneg hA hq))
    exact ⟨tendsto_integral_of_dominated_convergence bound hMeas hInt hDom
      (ae_of_all _ fun l => hConv (k, l)), fun n => hInt.mono' (hMeas n) (hDom n)⟩
  have hZero (n : ℕ) (k : Space3) (hk : 2 < ‖k‖) : f n k = 0 := by
    have hRow : (fun l => F n (k, l)) = (fun _ => (0 : ℂ)) := by
      funext l
      exact not_ne_iff.mp (fun h => (not_le_of_gt hk) (hSupport n k l h).1)
    change (∫ l, F n (k, l)) = 0
    rw [hRow, integral_zero]
  refine ⟨fun n => (hF n).stronglyMeasurable.integral_prod_right'.measurable,
    fun k => (hSlices k).1, ?_, fun n k => (hSlices k).2 n⟩
  intro n k
  refine ⟨?_, hZero n k⟩
  by_cases hk : ‖k‖ ≤ 2
  · exact hPrice hA k hk _ (ae_of_all _ fun l hl => (hSupport n k l hl).2)
  · rw [hZero n k (lt_of_not_ge hk), norm_zero]
    positivity

end QG.Scalar.Fields
