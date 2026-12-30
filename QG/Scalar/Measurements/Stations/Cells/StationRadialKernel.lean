import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The characteristic kernel of the free singular radial operator. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

def stationRadialCross (u v U V : ℝ) : ℝ :=
  (U-u)*(V-v)/((v-u)*(V-U))

def stationRadialKernel (P : ℝ → ℝ) (u v U V : ℝ) : ℝ :=
  P (stationRadialCross u v U V)

def stationRadialKernelU (P : ℝ → ℝ) (u v U V : ℝ) : ℝ :=
  deriv P (stationRadialCross u v U V) * ((U-v)*(V-v)/((v-u)^2*(V-U)))

/-- The shifted Legendre equation becomes the mixed characteristic equation. -/
theorem stationRadialKernel_deriv {P : ℝ → ℝ} {a : ℝ}
    (hP : ContDiff ℝ ∞ P)
    (hODE : ∀ t : ℝ, t*(1-t)*deriv (deriv P) t + (1-2*t)*deriv P t + a*P t = 0)
    {u v U V : ℝ} (hu : u < v) (hU : U < V) :
    HasDerivAt (fun w => stationRadialKernel P w v U V)
      (stationRadialKernelU P u v U V) u ∧
    HasDerivAt (fun w => stationRadialKernelU P u w U V)
      (-(a/(v-u)^2) * stationRadialKernel P u v U V) v := by
  have hvu : v-u ≠ 0 := sub_ne_zero.mpr hu.ne'
  have hVU : V-U ≠ 0 := sub_ne_zero.mpr hU.ne'
  let t := stationRadialCross u v U V
  let A (w : ℝ) := (U-w)*(V-w)/((w-u)^2*(V-U))
  let b := -(U-u)*(V-u)/((v-u)^2*(V-U))
  have hCrossU : HasDerivAt (fun w => stationRadialCross w v U V) (A v) u := by
    have hn : HasDerivAt (fun w => (U-w)*(V-v)) (-(V-v)) u := by
      simpa only [neg_one_mul] using (HasDerivAt.const_sub U (hasDerivAt_id' u)).mul_const (V-v)
    have hd : HasDerivAt (fun w => (v-w)*(V-U)) (-(V-U)) u := by
      simpa only [neg_one_mul] using (HasDerivAt.const_sub v (hasDerivAt_id' u)).mul_const (V-U)
    change HasDerivAt (fun w => (U-w)*(V-v)/((v-w)*(V-U))) (A v) u
    convert hn.fun_div hd (mul_ne_zero hvu hVU) using 1
    dsimp only [A]
    field_simp [hvu, hVU]
    ring
  have hCrossV : HasDerivAt (fun w => stationRadialCross u w U V) b v := by
    have hn : HasDerivAt (fun w => (U-u)*(V-w)) (-(U-u)) v := by
      simpa only [mul_neg_one] using (HasDerivAt.const_sub V (hasDerivAt_id' v)).const_mul (U-u)
    have hd : HasDerivAt (fun w => (w-u)*(V-U)) (V-U) v := by
      simpa only [one_mul] using (HasDerivAt.sub_const u (hasDerivAt_id' v)).mul_const (V-U)
    change HasDerivAt (fun w => (U-u)*(V-w)/((w-u)*(V-U))) b v
    convert hn.fun_div hd (mul_ne_zero hvu hVU) using 1
    dsimp only [b]
    field_simp [hvu, hVU]
    ring
  have hA : HasDerivAt A ((1-2*t)/(v-u)^2) v := by
    have hn : HasDerivAt (fun w => (U-w)*(V-w)) ((-1)*(V-v) + (U-v)*(-1)) v :=
      (HasDerivAt.const_sub U (hasDerivAt_id' v)).fun_mul (HasDerivAt.const_sub V (hasDerivAt_id' v))
    have hd : HasDerivAt (fun w => (w-u)^2*(V-U)) (2*(v-u)*(V-U)) v := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
        ((HasDerivAt.sub_const u (hasDerivAt_id' v)).fun_pow 2).mul_const (V-U)
    convert hn.fun_div hd (mul_ne_zero (pow_ne_zero _ hvu) hVU) using 1
    dsimp only [t, stationRadialCross]
    field_simp [hvu, hVU]
    ring
  have hProduct : b * A v = t*(1-t)/(v-u)^2 := by
    dsimp only [b, A, t, stationRadialCross]
    field_simp [hvu, hVU]
    ring
  refine ⟨(hP.differentiable (by simp) t).hasDerivAt.comp u hCrossU, ?_⟩
  have hDP : Differentiable ℝ (deriv P) :=
    (hP.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by norm_num)).differentiable_deriv_two
  have hValue :
      (deriv (deriv P) t * b) * A v + deriv P t * ((1-2*t)/(v-u)^2) =
        -(a/(v-u)^2) * P t := by
    rw [mul_assoc, hProduct]
    have hEq : t*(1-t)*deriv (deriv P) t + (1-2*t)*deriv P t = -a*P t := by
      linarith only [hODE t]
    calc
      _ = (t*(1-t)*deriv (deriv P) t + (1-2*t)*deriv P t)/(v-u)^2 := by ring
      _ = _ := by rw [hEq]; ring
  change HasDerivAt (fun w => deriv P (stationRadialCross u w U V) * A w)
    (-(a/(v-u)^2) * P t) v
  rw [← hValue]
  exact ((hDP t).hasDerivAt.comp v hCrossV).fun_mul hA

/-- The kernel argument stays in the unit interval on the causal region. -/
theorem stationRadialKernel_bound {P : ℝ → ℝ} {C : ℝ}
    (hP : ∀ t ∈ Icc (0:ℝ) 1, |P t| ≤ C ∧ |deriv P t| ≤ C)
    {u v U V : ℝ} (hu : u < v) (h : U ∈ Icc u v) (hV : v ≤ V) :
    |stationRadialKernel P u v U V| ≤ C ∧ |stationRadialKernelU P u v U V| ≤ C/(v-u) := by
  have hvu : 0 < v-u := sub_pos.mpr hu
  have hVU : 0 ≤ V-U := sub_nonneg.mpr (h.2.trans hV)
  have hRight₀ : 0 ≤ (V-v)/(V-U) := div_nonneg (sub_nonneg.mpr hV) hVU
  have hRight₁ : (V-v)/(V-U) ≤ 1 := div_le_one_of_le₀ (sub_le_sub_left h.2 V) hVU
  have hCross : stationRadialCross u v U V ∈ Icc (0:ℝ) 1 := by
    rw [stationRadialCross, ← div_mul_div_comm]
    refine ⟨mul_nonneg (div_nonneg (sub_nonneg.mpr h.1) hvu.le) hRight₀, ?_⟩
    calc
      _ ≤ 1 * ((V-v)/(V-U)) :=
        mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (sub_le_sub_right h.2 u) hvu.le) hRight₀
      _ ≤ 1 := by simpa only [one_mul] using hRight₁
  obtain ⟨hValue, hDeriv⟩ := hP _ hCross
  refine ⟨hValue, ?_⟩
  have hNumerator : 0 ≤ -(U-v) := neg_nonneg.mpr (sub_nonpos.mpr h.2)
  have hFactor : |(U-v)*(V-v)/((v-u)^2*(V-U))| ≤ 1/(v-u) := by
    rw [← div_mul_div_comm, abs_mul, abs_of_nonneg hRight₀, abs_div,
      abs_of_nonpos (sub_nonpos.mpr h.2), abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ -(U-v)/(v-u)^2 * 1 :=
        mul_le_mul_of_nonneg_left hRight₁ (div_nonneg hNumerator (sq_nonneg _))
      _ = -(U-v)/(v-u)^2 := mul_one _
      _ ≤ (v-u)/(v-u)^2 :=
        div_le_div_of_nonneg_right (by linarith only [h.1]) (sq_nonneg _)
      _ = 1/(v-u) := by field_simp [hvu.ne']
  rw [stationRadialKernelU, abs_mul]
  calc
    _ ≤ C * (1/(v-u)) := mul_le_mul hDeriv hFactor (abs_nonneg _) ((abs_nonneg _).trans hValue)
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
