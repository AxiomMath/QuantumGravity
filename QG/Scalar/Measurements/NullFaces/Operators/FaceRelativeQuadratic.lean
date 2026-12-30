import QG.Scalar.Measurements.NullFaces.Operators.FaceRelativeScalar
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Field

/-! The regularized finite variational comparison in two spectral bases. -/

noncomputable section
open scoped BigOperators ComplexConjugate

namespace QG.Scalar.Laboratory.RelativeVariational

def quadraticForm (a z : ℂ) (d : ℝ) : ℝ :=
  2 * (conj a * z).re - d * ‖z‖ ^ 2

def bestCoefficient (a : ℂ) (d : ℝ) : ℂ := d⁻¹ • a

theorem quadratic_bound (a z : ℂ) {d : ℝ} (hd : 0 < d) :
    quadraticForm a z d ≤ ‖a‖ ^ 2 / d := by
  apply (le_div_iff₀ hd).mpr
  simp only [quadraticForm, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sq_norm, Complex.normSq_apply]
  nlinarith only [sq_nonneg (a.re - d * z.re), sq_nonneg (a.im - d * z.im)]

theorem quadratic_attains (a : ℂ) {d : ℝ} (hd : 0 < d) :
    quadraticForm a (bestCoefficient a d) d = ‖a‖ ^ 2 / d := by
  simp only [quadraticForm, bestCoefficient, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    Complex.sq_norm, Complex.normSq_apply, Complex.mul_im, zero_mul, sub_zero]
  field_simp
  ring

def testValue {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (p : ι → ℝ) (q : κ → ℝ) (a z : ι → κ → ℂ) (x ε : ℝ) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ J, (1 - x) * quadraticForm (a i j) (z i j) (denominator (p i) (q j) x + ε)

def spectralValue {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (p : ι → ℝ) (q : κ → ℝ) (a : ι → κ → ℂ) (x ε : ℝ) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ J, (1 - x) * (‖a i j‖ ^ 2 / (denominator (p i) (q j) x + ε))

theorem finite_test_bound {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (p : ι → ℝ) (q : κ → ℝ) (a z : ι → κ → ℂ) {x ε : ℝ}
    (hp : ∀ i ∈ I, 0 ≤ p i) (hq : ∀ j ∈ J, 0 ≤ q j)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hε : 0 < ε) :
    testValue I J p q a z x ε ≤ spectralValue I J p q a x ε := by
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left (quadratic_bound _ _
    (add_pos_of_nonneg_of_pos (denominator_nonneg (hp i hi) (hq j hj) hx) hε))
    (sub_nonneg.mpr hx.2)

theorem finite_test_attains {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (p : ι → ℝ) (q : κ → ℝ) (a : ι → κ → ℂ) {x ε : ℝ}
    (hp : ∀ i ∈ I, 0 ≤ p i) (hq : ∀ j ∈ J, 0 ≤ q j)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hε : 0 < ε) :
    testValue I J p q a
      (fun i j => bestCoefficient (a i j) (denominator (p i) (q j) x + ε)) x ε =
      spectralValue I J p q a x ε := by
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [quadratic_attains _ (add_pos_of_nonneg_of_pos (denominator_nonneg (hp i hi) (hq j hj) hx) hε)]

end QG.Scalar.Laboratory.RelativeVariational
