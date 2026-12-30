import QG.ScalarModel.Observables
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The contracted square-root leg integrates over a ball whose radius
is controlled by the momentum of the remaining open leg. -/

noncomputable section

open MeasureTheory Filter Metric

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- The volume of the partner ball and the square-root leg yield the
order-`7/2` bound with its logarithmic factor. -/
theorem labSplitSingleContraction_sharp {A : ℝ} (hA : 0 ≤ A) (k : Space3)
    (F : Space3 → ℂ)
    (hF : ∀ᵐ l ∂volume, F l ≠ 0 →
      ‖l‖ ≤ ‖k‖ * (2 * Real.sqrt (Real.log (2 + 2 / ‖k‖))) ∧
      ‖F l‖ ≤ A * Real.log (2 + 2 / ‖k‖) * Real.sqrt ‖l‖) :
    ‖∫ l, F l‖ ≤ (4 * Real.pi / 3 * (2 : ℝ) ^ (7 / 2 : ℝ)) * A *
      ‖k‖ ^ (7 / 2 : ℝ) * Real.log (2 + 2 / ‖k‖) ^ (11 / 4 : ℝ) := by
  let t := ‖k‖
  let q := Real.log (2 + 2 / t)
  let r := t * (2 * Real.sqrt q)
  let U := closedBall (0 : Space3) r
  let M := A * q * Real.sqrt r
  have ht : 0 ≤ t := norm_nonneg k
  have hq : 0 ≤ q := Real.log_nonneg
    (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht])
  have hr : 0 ≤ r := by unfold r; positivity
  have hU : MeasurableSet U := isClosed_closedBall.measurableSet
  have hInt : Integrable (U.indicator (fun _ => M)) volume :=
    (integrable_indicator_iff hU).mpr (integrableOn_const measure_closedBall_lt_top.ne)
  have hPoint : ∀ᵐ l ∂volume, ‖F l‖ ≤ U.indicator (fun _ => M) l := by
    filter_upwards [hF] with l hl
    by_cases hz : F l = 0
    · rw [hz, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by unfold M; positivity) l
    have hMem : l ∈ U := mem_closedBall_zero_iff.mpr (hl hz).1
    rw [Set.indicator_of_mem hMem]
    exact (hl hz).2.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hl hz).1) (mul_nonneg hA hq))
  have hVolume : volume U = ENNReal.ofReal ((4 * Real.pi / 3) * r ^ 3) := by
    unfold U
    rw [EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow hr,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hPower : r ^ 3 * Real.sqrt r = r ^ (7 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast r 3,
      ← Real.rpow_add_of_nonneg hr (by norm_num) (by norm_num)]
    norm_num
  have hExpand : r ^ (7 / 2 : ℝ) =
      t ^ (7 / 2 : ℝ) * ((2 : ℝ) ^ (7 / 2 : ℝ) * q ^ (7 / 4 : ℝ)) := by
    unfold r
    rw [Real.mul_rpow ht (by positivity), Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
      (Real.sqrt_nonneg _), Real.sqrt_eq_rpow q, ← Real.rpow_mul hq]
    norm_num
  have hLogPower : q * q ^ (7 / 4 : ℝ) = q ^ (11 / 4 : ℝ) := by
    calc
      _ = q ^ (1 : ℝ) * q ^ (7 / 4 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add_of_nonneg hq (by norm_num) (by norm_num)]
        norm_num
  apply (norm_integral_le_of_norm_le hInt hPoint).trans_eq
  rw [integral_indicator_const M hU, measureReal_def, hVolume, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul]
  calc
    _ = (4 * Real.pi / 3) * A * q * (r ^ 3 * Real.sqrt r) := by unfold M; ring
    _ = (4 * Real.pi / 3 * (2 : ℝ) ^ (7 / 2 : ℝ)) * A *
        t ^ (7 / 2 : ℝ) * (q * q ^ (7 / 4 : ℝ)) := by rw [hPower, hExpand]; ring
    _ = _ := by rw [hLogPower]

/-- On radii at most two, the logarithmic cost uses one power of the
remaining momentum and leaves an order-`5/2` estimate. -/
theorem labSplitSingleContraction :
    ∃ C ≥ (0 : ℝ), ∀ {A : ℝ}, 0 ≤ A → ∀ (k : Space3), ‖k‖ ≤ 2 →
      ∀ (F : Space3 → ℂ), (∀ᵐ l ∂volume, F l ≠ 0 →
        ‖l‖ ≤ ‖k‖ * (2 * Real.sqrt (Real.log (2 + 2 / ‖k‖))) ∧
        ‖F l‖ ≤ A * Real.log (2 + 2 / ‖k‖) * Real.sqrt ‖l‖) →
      ‖∫ l, F l‖ ≤ C * A * ‖k‖ ^ (5 / 2 : ℝ) := by
  let J := 4 * Real.pi / 3 * (2 : ℝ) ^ (7 / 2 : ℝ)
  let B := (11 / 4 : ℝ) ^ (11 / 4 : ℝ)
  refine ⟨J * B * 6, by unfold J B; positivity, ?_⟩
  intro A hA k hk F hF
  let t := ‖k‖
  let x := 2 + 2 / t
  have ht : 0 ≤ t := norm_nonneg k
  have hx : 1 ≤ x := by unfold x; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht]
  have hLog : Real.log x ^ (11 / 4 : ℝ) ≤ B * x := by
    calc
      _ ≤ (x ^ (4 / 11 : ℝ) / (4 / 11 : ℝ)) ^ (11 / 4 : ℝ) :=
        Real.rpow_le_rpow (Real.log_nonneg hx)
          (Real.log_le_rpow_div (zero_le_one.trans hx) (by norm_num)) (by norm_num)
      _ = _ := by
        rw [Real.div_rpow (Real.rpow_nonneg (zero_le_one.trans hx) _) (by norm_num),
          ← Real.rpow_mul (zero_le_one.trans hx),
          show (4 / 11 : ℝ) * (11 / 4 : ℝ) = 1 by norm_num, Real.rpow_one,
          div_eq_mul_inv, ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4 / 11)]
        unfold B
        rw [show (4 / 11 : ℝ)⁻¹ = 11 / 4 by norm_num, mul_comm]
  have hRadius : t * x ≤ 6 := by
    by_cases hzero : t = 0
    · rw [hzero, zero_mul]
      norm_num
    unfold x
    rw [mul_add, ← mul_div_assoc, mul_comm t 2, mul_div_cancel_right₀ _ hzero]
    linarith [show t ≤ 2 from hk]
  have hSpare : t ^ (7 / 2 : ℝ) = t ^ (5 / 2 : ℝ) * t := by
    rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num,
      Real.rpow_add_of_nonneg ht (by norm_num) (by norm_num), Real.rpow_one]
  calc
    ‖∫ l, F l‖ ≤ J * A * t ^ (7 / 2 : ℝ) * Real.log x ^ (11 / 4 : ℝ) :=
      labSplitSingleContraction_sharp hA k F hF
    _ ≤ J * A * t ^ (7 / 2 : ℝ) * (B * x) :=
      mul_le_mul_of_nonneg_left hLog (by unfold J; positivity)
    _ = (J * B * A * t ^ (5 / 2 : ℝ)) * (t * x) := by rw [hSpare]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hRadius (by unfold J B; positivity)).trans_eq (by ring)

end QG.Scalar.Fields
