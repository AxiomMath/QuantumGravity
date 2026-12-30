import QG.Scalar.BlackHoles.Barriers.RadialWaves.RightTail
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section

namespace QG.Scalar.Barriers

open Complex

def rightInverse (k r : ℝ) : ℂ := ((k : ℂ) * r)⁻¹

/-- The degree-`D` inverse-power approximation to the factored incoming wave. -/
def rightApprox (k a s : ℝ) (D : ℕ) (r : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (D + 1), rightCoeff k a s j * rightInverse k r ^ j

def rightSlope (k a s : ℝ) (D : ℕ) (r : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (D + 1),
    (-(k : ℂ) * j * rightCoeff k a s j) * rightInverse k r ^ (j + 1)

def rightCurvature (k a s : ℝ) (D : ℕ) (r : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (D + 1),
    ((k : ℂ) ^ 2 * j * ((j : ℂ) + 1) * rightCoeff k a s j) * rightInverse k r ^ (j + 2)

private theorem rightInverse_deriv {k r : ℝ} (hk : k ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (rightInverse k) (-(k : ℂ) * rightInverse k r ^ 2) r := by
  have h : HasDerivAt (fun r : ℝ => (k : ℂ) * (r : ℂ)) (k : ℂ) r := by
    simpa only [ofRealCLM_apply, mul_one, ofReal_one] using
      ((ofRealCLM.hasDerivAt (x := r)).const_mul (k : ℂ))
  have hne : (k : ℂ) * (r : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero hk hr
  change HasDerivAt (fun y : ℝ => ((k : ℂ) * (y : ℂ))⁻¹)
    (-(k : ℂ) * (((k : ℂ) * (r : ℂ))⁻¹) ^ 2) r
  simpa only [div_eq_mul_inv, inv_pow] using h.fun_inv hne

private theorem rightPower_deriv {k r : ℝ} (hk : k ≠ 0) (hr : r ≠ 0) (j : ℕ) :
    HasDerivAt (fun r => rightInverse k r ^ j)
      (-(k : ℂ) * j * rightInverse k r ^ (j + 1)) r := by
  cases j with
  | zero =>
    simpa using hasDerivAt_const r (1 : ℂ)
  | succ j =>
    convert (rightInverse_deriv hk hr).fun_pow (j + 1) using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_add]
    ring

theorem rightApprox_deriv (a s : ℝ) (D : ℕ) {k r : ℝ} (hk : k ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (rightApprox k a s D) (rightSlope k a s D r) r := by
  unfold rightApprox rightSlope
  refine HasDerivAt.fun_sum fun j _ => ?_
  convert (rightPower_deriv hk hr j).const_mul (rightCoeff k a s j) using 1
  ring

theorem rightSlope_deriv (a s : ℝ) (D : ℕ) {k r : ℝ} (hk : k ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (rightSlope k a s D) (rightCurvature k a s D r) r := by
  unfold rightSlope rightCurvature
  refine HasDerivAt.fun_sum fun j _ => ?_
  convert (rightPower_deriv hk hr (j + 1)).const_mul (-(k : ℂ) * j * rightCoeff k a s j) using 1
  simp only [Nat.cast_add, Nat.cast_one]
  ring

/-- The radial operator for the plane wave factored from the incoming solution. -/
def rightRadialOperator (k a s : ℝ) (g : ℝ → ℂ) (r : ℝ) : ℂ :=
  (1 - 2 / (r : ℂ)) * deriv (deriv g) r +
    (2 / (r : ℂ) ^ 2 - 2 * I * k) * deriv g r -
    (a / (r : ℂ) ^ 2 + 2 * (1 - (s : ℂ) ^ 2) / (r : ℂ) ^ 3) * g r

theorem right_radial_residual (a s : ℝ) (D : ℕ) {k r : ℝ} (hk : k ≠ 0) (hr : r ≠ 0) :
    rightRadialOperator k a s (rightApprox k a s D) r =
      (k : ℂ) ^ 2 *
        (-(2 * I * (↑(D + 1 : ℕ) : ℂ) * rightCoeff k a s (D + 1) * rightInverse k r ^ (D + 2)) -
          (↑(2 * k * rightQuadratic s (D + 1)) : ℂ) * rightCoeff k a s D * rightInverse k r ^ (D + 3)) := by
  have hnear : Filter.EventuallyEq (nhds r) (deriv (rightApprox k a s D)) (rightSlope k a s D) := by
    have hs : {y : ℝ | y ≠ 0} ∈ nhds r := isOpen_ne.mem_nhds hr
    exact Filter.mem_of_superset hs fun y hy => (rightApprox_deriv a s D hk hy).deriv
  let x := rightInverse k r
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hx : (r : ℂ)⁻¹ = (k : ℂ) * x := by
    dsimp [x, rightInverse]
    field_simp
  unfold rightRadialOperator
  rw [(rightApprox_deriv a s D hk hr).deriv, hnear.deriv_eq, (rightSlope_deriv a s D hk hr).deriv]
  change (1 - 2 / (r : ℂ)) * rightCurvature k a s D r +
    (2 / (r : ℂ) ^ 2 - 2 * I * k) * rightSlope k a s D r -
    (a / (r : ℂ) ^ 2 + 2 * (1 - (s : ℂ) ^ 2) / (r : ℂ) ^ 3) * rightApprox k a s D r = _
  simp only [div_eq_mul_inv, ← inv_pow, hx]
  rw [← right_series_residual k a s x D]
  unfold rightCurvature rightSlope rightApprox
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change (1 - 2 * (↑k * x)) * ((↑k ^ 2 * ↑j * (↑j + 1) * rightCoeff k a s j) * x ^ (j + 2)) +
    (2 * (↑k * x) ^ 2 - 2 * I * ↑k) * ((-↑k * ↑j * rightCoeff k a s j) * x ^ (j + 1)) -
    (↑a * (↑k * x) ^ 2 + 2 * (1 - ↑s ^ 2) * (↑k * x) ^ 3) * (rightCoeff k a s j * x ^ j) =
    ↑k ^ 2 * rightTerm k a s x j
  unfold rightTerm rightLinear rightQuadratic
  push_cast
  simp only [pow_add]
  ring

/-- Coefficients when the powers are written as `r⁻ʲ` instead of `(kr)⁻ʲ`. -/
def rightRadialCoeff (k a s : ℝ) (j : ℕ) : ℂ := rightCoeff k a s j / (k : ℂ) ^ j

theorem right_radial_residual_powers (a s : ℝ) (D : ℕ) {k r : ℝ} (hk : k ≠ 0) (hr : r ≠ 0) :
    rightRadialOperator k a s (rightApprox k a s D) r =
      -(2 * I * k * (↑(D + 1 : ℕ) : ℂ) * rightRadialCoeff k a s (D + 1) * ((r : ℂ) ^ (D + 2))⁻¹) -
        (↑(2 * rightQuadratic s (D + 1)) : ℂ) * rightRadialCoeff k a s D * ((r : ℂ) ^ (D + 3))⁻¹ := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  rw [right_radial_residual a s D hk hr]
  simp only [rightRadialCoeff, rightInverse, inv_pow, mul_pow, pow_add]
  push_cast
  field_simp

end QG.Scalar.Barriers
