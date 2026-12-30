import QG.Scalar.BlackHoles.Barriers.RadialWaves.TrialWaveHighFrequencySeedFinite

/-! The differentiated equation of the literal Rodrigues polynomial. -/

noncomputable section
open QG.ScalarModel.BH Polynomial
open scoped ContDiff

namespace QG.Scalar.Laboratory

open private polynomial_eval_iteratedDeriv legendre_smooth legendre_deriv_eq_zero
  from QG.Scalar.BlackHoles.Barriers.RadialWaves.TrialWaveHighFrequencySeedFinite

private def areaRodriguesPolynomial (l : ℕ) : ℝ[X] := (X^2-1)^l

private theorem areaDerivative_X_sq :
    derivative ((X : ℝ[X])^2) = C 2 * X := by
  norm_num [derivative_X_pow]

private theorem areaRodrigues_first (l : ℕ) :
    let P := areaRodriguesPolynomial l
    derivative P * X^2 - derivative P = C (2*(l : ℝ)) * (P * X) := by
  cases l with
  | zero => simp [areaRodriguesPolynomial]
  | succ l =>
    simp only [areaRodriguesPolynomial]
    rw [derivative_pow, pow_succ (X^2 - 1 : ℝ[X]) l]
    simp only [Nat.add_one_sub_one, derivative_sub, derivative_one, sub_zero,
      areaDerivative_X_sq, Nat.cast_succ, map_mul]
    ring

private theorem areaDerivative_iterate_add (P Q : ℝ[X]) (n : ℕ) :
    derivative^[n] (P+Q) = derivative^[n] P + derivative^[n] Q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, derivative_add,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

private theorem areaRodrigues_ode (l j : ℕ) (t : ℝ) :
    let P := areaRodriguesPolynomial l
    let d := l+j
    (1-t^2) * (derivative^[d+2] P).eval t -
      (2*((j : ℝ)+1)) * t * (derivative^[d+1] P).eval t +
      ((l : ℝ)*((l : ℝ)+1) - (j : ℝ)*((j : ℝ)+1)) * (derivative^[d] P).eval t = 0 := by
  intro P d
  have h := congrArg (fun q : ℝ[X] => derivative^[d] (derivative q)) (areaRodrigues_first l)
  change derivative^[d] (derivative (derivative P * X^2 - derivative P)) =
    derivative^[d] (derivative (C (2*(l : ℝ)) * (P * X))) at h
  have hD : derivative (derivative P) = derivative^[2] P := by
    simp [Function.iterate_succ_apply']
  simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
    areaDerivative_X_sq, derivative_X, mul_one, hD,
    show derivative P * (C (2 : ℝ) * X) = C 2 * (derivative P * X) from by ring] at h
  simp only [iterate_derivative_sub, areaDerivative_iterate_add,
    iterate_derivative_derivative_mul_X_sq, iterate_derivative_C_mul,
    iterate_derivative_derivative_mul_X, ← Function.iterate_add_apply] at h
  have hEval := congrArg (fun q : ℝ[X] => q.eval t) h
  have hCast : ((d*(d-1) : ℕ) : ℝ) = (d : ℝ)^2 - d := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.cast_sub (Nat.le_mul_self d), Nat.cast_mul, pow_two]
  have hd : (d : ℝ) = (l : ℝ) + j := by norm_cast
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, nsmul_eq_mul,
    eval_natCast] at hEval
  rw [hCast, Nat.cast_mul, hd] at hEval
  norm_num at hEval
  simp only [← Function.iterate_succ_apply] at hEval
  linear_combination -hEval

/-- The coefficient at derivative order j obeys the differentiated
Legendre equation on the entire real line. -/
theorem areaLegendre_iteratedEquation (l j : ℕ) (t : ℝ) :
    (1-t^2) * iteratedDeriv (j+2) (legendre l) t -
      (2*((j : ℝ)+1))*t*iteratedDeriv (j+1) (legendre l) t +
      ((l : ℝ)*((l : ℝ)+1) - (j : ℝ)*((j : ℝ)+1))*iteratedDeriv j (legendre l) t = 0 := by
  let P := areaRodriguesPolynomial l
  let c : ℝ := ((2:ℝ)^l*l.factorial)⁻¹
  have hLeg : legendre l = fun x => c * iteratedDeriv l (fun t => P.eval t) x := by
    funext x
    unfold legendre
    simp only [P, areaRodriguesPolynomial, eval_pow, eval_sub, eval_X, eval_one, c, div_eq_inv_mul]
  have h (k : ℕ) : iteratedDeriv k (legendre l) t = c * (derivative^[l+k] P).eval t := by
    rw [hLeg, iteratedDeriv_const_mul_field]
    have he : iteratedDeriv k (iteratedDeriv l (fun t => P.eval t)) =
        iteratedDeriv (l+k) (fun t => P.eval t) := by
      simp only [iteratedDeriv_eq_iterate, add_comm l k, Function.iterate_add_apply]
    rw [congrFun he t, congrFun (polynomial_eval_iteratedDeriv P _) t]
  have hEval := areaRodrigues_ode l j t
  rw [h, h, h, ← Nat.add_assoc, ← Nat.add_assoc]
  linear_combination c * hEval

end QG.Scalar.Laboratory
