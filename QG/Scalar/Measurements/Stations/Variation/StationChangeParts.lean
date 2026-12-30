import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integration by parts for the radial shear term at the initial cut. -/

open MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The velocity identity extends the full product derivative continuously to the endpoints. -/
theorem stationChange_parts {b c : ℝ} (hb : 0 < b)
    {A q T M f : ℝ → ℝ}
    (hA : ∀ r ∈ Icc 0 b, ContDiffAt ℝ 1 A r ∧ 0 < A r)
    (hq : ∀ r ∈ Icc 0 b, ContDiffAt ℝ 1 q r)
    (ht : ContinuousOn T (Icc 0 b)) (hm : ContinuousOn M (Icc 0 b))
    (hf : ContinuousOn f (Icc 0 b)) (hend : q b = 0)
    (hd : ∀ r ∈ Ioo 0 b, DifferentiableAt ℝ (fun s => T s / (A s)^2) r)
    (he : ∀ r ∈ Ioo 0 b, f r = -c * (M r / A r -
      r * A r * deriv (fun s => T s / (A s)^2) r)) :
    (∫ r in (0:ℝ)..b, f r * q r) =
      -c * ∫ r in (0:ℝ)..b, M r * ((A r)⁻¹ * q r) +
        T r * ((A r)⁻¹ * (q r + r * deriv q r) + deriv A r / (A r)^2 * (r * q r)) := by
  let W (r : ℝ) := M r * ((A r)⁻¹ * q r) +
    T r * ((A r)⁻¹ * (q r + r * deriv q r) + deriv A r / (A r)^2 * (r * q r))
  let P (r : ℝ) := c * ((r * A r * q r) * (T r / (A r)^2))
  have hACont : ContinuousOn A (Icc 0 b) := fun r hr =>
    (hA r hr).1.continuousAt.continuousWithinAt
  have hqCont : ContinuousOn q (Icc 0 b) := fun r hr =>
    (hq r hr).continuousAt.continuousWithinAt
  have hADeriv : ContinuousOn (deriv A) (Icc 0 b) := fun r hr =>
    ((hA r hr).1.derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hqDeriv : ContinuousOn (deriv q) (Icc 0 b) := fun r hr =>
    ((hq r hr).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hANe (r : ℝ) (hr : r ∈ Icc 0 b) : A r ≠ 0 := (hA r hr).2.ne'
  have hAPowNe (r : ℝ) (hr : r ∈ Icc 0 b) : (A r)^2 ≠ 0 := pow_ne_zero 2 (hANe r hr)
  have hAInv := hACont.inv₀ hANe
  have hW : ContinuousOn W (Icc 0 b) :=
    (hm.mul (hAInv.mul hqCont)).add (ht.mul
      ((hAInv.mul (hqCont.add (continuous_id.continuousOn.mul hqDeriv))).add
        ((hADeriv.div (hACont.pow 2) hAPowNe).mul (continuous_id.continuousOn.mul hqCont))))
  have hP : ContinuousOn P (Icc 0 b) :=
    continuousOn_const.mul (((continuous_id.continuousOn.mul hACont).mul hqCont).mul
      (ht.div (hACont.pow 2) hAPowNe))
  have hDerivative (r : ℝ) (hr : r ∈ Ioo 0 b) : HasDerivAt P (f r * q r + c * W r) r := by
    have hr' := Ioo_subset_Icc_self hr
    have hWeight := ((hasDerivAt_id' r).fun_mul
      (hA r hr').1.differentiableAt_one.hasDerivAt).fun_mul
      (hq r hr').differentiableAt_one.hasDerivAt
    refine ((hWeight.fun_mul (hd r hr).hasDerivAt).const_mul c).congr_deriv ?_
    dsimp only [W, id_eq]
    rw [he r hr]
    field_simp [hANe r hr']
    ring
  have hVelocityInt : IntervalIntegrable (fun r => f r * q r) volume 0 b :=
    (hf.mul hqCont).intervalIntegrable_of_Icc hb.le
  have hWeightInt : IntervalIntegrable (fun r => c * W r) volume 0 b :=
    (continuousOn_const.mul hW).intervalIntegrable_of_Icc hb.le
  have hIntegral := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le hP hDerivative
    (hVelocityInt.add hWeightInt)
  have hPZero : P 0 = 0 := by simp [P]
  have hPEnd : P b = 0 := by simp [P, hend]
  rw [intervalIntegral.integral_add hVelocityInt hWeightInt, intervalIntegral.integral_const_mul,
    hPEnd, hPZero, sub_zero] at hIntegral
  change _ = -c * (∫ r in (0:ℝ)..b, W r)
  linarith only [hIntegral]

end QG.Scalar.Measurements.Stations
