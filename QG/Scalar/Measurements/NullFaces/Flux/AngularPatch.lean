import QG.Scalar.Measurements.Survey.Apparatus.FlatAccess
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Polynomial angular weights and cancellation of their affine derivatives
in the exact supported-potential flux. -/

noncomputable section

open scoped Topology
open QG.ScalarModel QG.Canonical.Null
open QG.ScalarModel.Null (Species ModeIndex Harmonics angular readScalar dot2 polarA)

namespace QG.Scalar.Laboratory

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} {z : Label}

/-- The odd squared multiplier, also the common zero factor for degrees zero and one. -/
def angularFactorPoly : Polynomial ℝ := Polynomial.X * (Polynomial.X - Polynomial.C 2)

private theorem angularFactor_eval (n : ℝ) :
    angularFactorPoly.eval n = n * (n - 2) := by
  simp [angularFactorPoly]

/-- The determinant polynomial of the canonical polar matrix. Completing
the square eliminates the square root from its first column. -/
def polarDetPoly (D : Diamond e b z) (r : ℝ) : Polynomial ℝ :=
  let φ := φr D r
  let u := φu D r
  let v := D.V (0, r)
  let w := Polynomial.C c.gamma⁻¹ * Polynomial.X *
      ((Polynomial.X + Polynomial.C 1) * Polynomial.C (r * D.k (0, r)) - Polynomial.C (3*v)) +
    Polynomial.X * Polynomial.C (v*r^2*φ^2/4)
  Polynomial.C (r^2*(r*u)^2/c.gamma) * angularFactorPoly +
    (w - Polynomial.X * Polynomial.C (r^2*φ/2*(r*u)))^2

theorem polarDetPoly_eval (D : Diamond e b z) (r n : ℝ) (hn : 0 ≤ n*(n-2)) :
    (polarDetPoly D r).eval n = (polarM D n r).det := by
  unfold polarDetPoly polarM
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, angularFactor_eval,
    Matrix.det_fin_two, dot2, Fin.sum_univ_two, polarC, polarG,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.of_apply, mul_zero, zero_add]
  have hA : (polarA c n)^2 = n*(n-2)/c.gamma :=
    Real.sq_sqrt (div_nonneg hn (QG.Geometry.gamma_pos c).le)
  simp only [polarW]
  rw [show polarA c n * r * (polarA c n * r) = (polarA c n)^2*r^2 by ring, hA]
  ring

/-- A polynomial in the nonnegative spherical Laplace eigenvalue
for the square of each canonical angular multiplier. -/
def angularSquarePoly (D : Diamond e b z) (r : ℝ) (s : Species) : Polynomial ℝ :=
  let even := angularFactorPoly^4 * (polarDetPoly D r)^4
  match s with
  | .odd => angularFactorPoly
  | .scalar => even
  | .polar => Polynomial.C c.gamma⁻¹ * angularFactorPoly * even

/-- The coefficient read from the raw potential before the physical multiplier. -/
def potentialMode (H : Harmonics) (a : Species → Function4) (j : ModeIndex) (t : ℝ) : ℝ :=
  readScalar H j (fun v => a j.type (t,v))

def angularMultiplier (D : Diamond e b z) (j : ModeIndex) (t : ℝ) : ℝ :=
  let r := Function.invFunOn D.affine (Set.Icc 0 D.rim) t
  let n := angular j
  let d := n*(n-2)
  let p := d^2 * (polarM D n r).det^2
  if j.degree < 2 then 0 else
    match j.type with
    | .odd => Real.sqrt d
    | .polar => polarA c n * p
    | .scalar => p

theorem angularRead_eq_mul (H : Harmonics) (D : Diamond e b z)
    (a : Species → Function4) (j : ModeIndex) :
    angularRead H D a j = fun t => potentialMode H a j t * angularMultiplier D j t := by
  funext t
  unfold angularRead potentialMode angularMultiplier
  by_cases hj : j.degree < 2
  · simp only [hj, ite_true, mul_zero]
  · simp only [hj, ite_false]
    rfl

private theorem high_angularFactor_nonneg (j : ModeIndex) (hj : 2 ≤ j.degree) :
    0 ≤ angular j * (angular j - 2) := by
  have hjr : (2:ℝ) ≤ j.degree := by exact_mod_cast hj
  have h : 2 ≤ angular j := by
    unfold angular
    nlinarith [mul_nonneg (show (0:ℝ) ≤ j.degree by positivity) (sub_nonneg.mpr hjr)]
  exact mul_nonneg (by linarith) (sub_nonneg.mpr h)

private theorem low_angularFactor_eq_zero (j : ModeIndex) (hj : j.degree < 2) :
    angular j * (angular j - 2) = 0 := by
  obtain h | h : j.degree = 0 ∨ j.degree = 1 := by omega
  · norm_num [angular, h]
  · norm_num [angular, h]

/-- The polynomial formula includes the discarded low degrees because its common
factor is zero at those eigenvalues. -/
theorem angularMultiplier_sq (D : Diamond e b z) (j : ModeIndex) (t : ℝ) :
    (angularMultiplier D j t)^2 =
      (angularSquarePoly D (Function.invFunOn D.affine (Set.Icc 0 D.rim) t) j.type).eval
        (angular j) := by
  by_cases hj : j.degree < 2
  · have hz := low_angularFactor_eq_zero j hj
    cases ht : j.type <;>
      simp [angularMultiplier, angularSquarePoly, hj, angularFactor_eval, hz]
  · have hd := high_angularFactor_nonneg j (Nat.le_of_not_gt hj)
    have hA : (polarA c (angular j))^2 = angular j*(angular j-2)/c.gamma :=
      Real.sq_sqrt (div_nonneg hd (QG.Geometry.gamma_pos c).le)
    cases ht : j.type
    · simp only [angularMultiplier, hj, ite_false, ht, angularSquarePoly, Polynomial.eval_mul,
        Polynomial.eval_pow, angularFactor_eval, polarDetPoly_eval _ _ _ hd]
      ring
    · simp [angularMultiplier, hj, ht, angularSquarePoly, angularFactor_eval, Real.sq_sqrt hd]
    · simp only [angularMultiplier, hj, ite_false, ht, angularSquarePoly, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, angularFactor_eval, polarDetPoly_eval _ _ _ hd,
        mul_pow, hA]
      ring

/-- The two radial derivatives hitting the shared coefficient cancel,
leaving a single angular differential weight. -/
theorem angularRead_flux_integrand (H : Harmonics) (D : Diamond e b z)
    (a a' : Species → Function4) (j : ModeIndex) (t : ℝ)
    (ha : DifferentiableAt ℝ (potentialMode H a j) t)
    (ha' : DifferentiableAt ℝ (potentialMode H a' j) t)
    (hM : DifferentiableAt ℝ (angularMultiplier D j) t) :
    angularRead H D a j t * deriv (angularRead H D a' j) t -
        deriv (angularRead H D a j) t * angularRead H D a' j t =
      (angularSquarePoly D (Function.invFunOn D.affine (Set.Icc 0 D.rim) t) j.type).eval
        (angular j) * (potentialMode H a j t * deriv (potentialMode H a' j) t -
          deriv (potentialMode H a j) t * potentialMode H a' j t) := by
  rw [angularRead_eq_mul, angularRead_eq_mul, ← angularMultiplier_sq]
  rw [deriv_fun_mul ha' hM, deriv_fun_mul ha hM]
  ring

end QG.Scalar.Laboratory
