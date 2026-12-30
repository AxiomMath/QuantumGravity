import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Tactic.LinearCombination

/-! The shifted Legendre polynomial used in the radial characteristic kernel. -/

open scoped ContDiff Polynomial

namespace QG.Scalar.Measurements.Stations

open Polynomial

set_option autoImplicit false

/-- The real evaluation of the shifted Legendre polynomial is normalized at zero. -/
noncomputable def stationRadialLegendre (n : ℕ) (t : ℝ) : ℝ :=
  (shiftedLegendre n).eval₂ (Int.castRingHom ℝ) t

private theorem shiftedLegendre_coeff_step (n k : ℕ) :
    ((k : ℤ) + 1)^2 * (shiftedLegendre n).coeff (k+1) =
      ((k : ℤ) * (k+1) - (n : ℤ) * (n+1)) * (shiftedLegendre n).coeff k := by
  by_cases hk : k ≤ n
  · have hleft : (n.choose (k+1) : ℤ) * ((k : ℤ)+1) =
        (n.choose k : ℤ) * ((n : ℤ)-k) := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk] using
        congrArg (fun m : ℕ => (m : ℤ)) (Nat.choose_succ_right_eq n k)
    have hright : ((n+(k+1)).choose n : ℤ) * ((k : ℤ)+1) =
        ((n+k).choose n : ℤ) * ((n : ℤ)+k+1) := by
      have h := Nat.choose_mul_succ_eq (n+k) n
      rw [show n+k+1-n = k+1 by omega, Nat.add_assoc n k 1] at h
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, add_assoc] using
        (congrArg (fun m : ℕ => (m : ℤ)) h).symm
    calc
      _ = -((-1 : ℤ)^k * ((n.choose (k+1) : ℤ) * ((k : ℤ)+1)) *
          (((n+(k+1)).choose n : ℤ) * ((k : ℤ)+1))) := by
        rw [coeff_shiftedLegendre, pow_succ]
        ring
      _ = _ := by
        rw [hleft, hright, coeff_shiftedLegendre]
        ring
  · have hk' : n < k := Nat.lt_of_not_ge hk
    simp [coeff_shiftedLegendre, Nat.choose_eq_zero_of_lt hk',
      Nat.choose_eq_zero_of_lt (hk'.trans (Nat.lt_succ_self k))]

private theorem shiftedLegendre_divergence (n : ℕ) :
    let p := shiftedLegendre n
    derivative (X * (p.derivative - X * p.derivative)) + C ((n : ℤ)*(n+1)) * p = 0 := by
  let p := shiftedLegendre n
  have hshift (k : ℕ) : (X * p.derivative).coeff k = p.coeff k * (k : ℤ) := by
    cases k with
    | zero => simp
    | succ k => simp only [coeff_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one]
  apply Polynomial.ext
  intro k
  simp only [coeff_add, coeff_derivative, coeff_X_mul, coeff_sub, coeff_C_mul, coeff_zero]
  rw [hshift]
  linear_combination shiftedLegendre_coeff_step n k

/-- The radial Legendre function is smooth and satisfies the shifted Legendre equation. -/
theorem stationRadialLegendre_ode (n : ℕ) :
    ContDiff ℝ ∞ (stationRadialLegendre n) ∧ stationRadialLegendre n 0 = 1 ∧
    ∀ t : ℝ, t*(1-t)*deriv (deriv (stationRadialLegendre n)) t +
      (1-2*t)*deriv (stationRadialLegendre n) t +
      (n:ℝ)*(n+1)*stationRadialLegendre n t = 0 := by
  have hP : stationRadialLegendre n = fun t : ℝ => aeval t (shiftedLegendre n) := by
    funext t
    rw [stationRadialLegendre, aeval_def, algebraMap_int_eq]
  rw [hP]
  refine ⟨(shiftedLegendre n).contDiff_aeval _, ?_, ?_⟩
  · simp [aeval_def, eval₂_at_zero, coeff_shiftedLegendre]
  · intro t
    have hderiv : deriv (fun x : ℝ => aeval x (shiftedLegendre n)) =
        fun x : ℝ => aeval x (shiftedLegendre n).derivative :=
      funext fun x => (shiftedLegendre n).deriv_aeval (x := x)
    rw [hderiv, Polynomial.deriv_aeval]
    have hp := congrArg (fun q : ℤ[X] => aeval t q) (shiftedLegendre_divergence n)
    simp only [derivative_mul, derivative_X, map_add, map_sub, map_mul,
      map_zero, map_one, aeval_X, aeval_C, algebraMap_int_eq, Int.coe_castRingHom,
      Int.cast_natCast] at hp
    linear_combination hp


end QG.Scalar.Measurements.Stations
