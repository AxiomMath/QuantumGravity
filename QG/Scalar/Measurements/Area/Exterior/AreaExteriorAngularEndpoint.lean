import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact endpoint terms of the angular oscillation along a signed null ray. -/

noncomputable section
open MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Laboratory

/-- The unnormalized angular integral with the physical vertex at `u = -1`. -/
def exteriorAngularIntegral (z : ℂ) (P : ℝ → ℂ) : ℂ :=
  ∫ u in (-1 : ℝ)..1, Complex.exp (z * (1 + (u : ℂ))) * P u

private theorem exteriorAngular_deriv (z : ℂ) (u : ℝ) :
    HasDerivAt (fun v : ℝ => Complex.exp (z * (1 + (v : ℂ))))
      (Complex.exp (z * (1 + (u : ℂ))) * z) u := by
  simpa only [Complex.ofReal_one, mul_one, add_zero] using
    ((((hasDerivAt_id' u).ofReal_comp).const_add 1).const_mul z).cexp

private theorem exteriorAngular_step {P : ℝ → ℂ} (hP : ContDiff ℝ 1 P) {z : ℂ} (hz : z ≠ 0) :
    exteriorAngularIntegral z P =
      (Complex.exp (2*z) * P 1 - P (-1) - exteriorAngularIntegral z (deriv P)) / z := by
  let E (u : ℝ) := Complex.exp (z * (1 + (u : ℂ)))
  have hE : Continuous E := continuous_iff_continuousAt.mpr fun u =>
    (exteriorAngular_deriv z u).continuousAt
  have hF (u : ℝ) : HasDerivAt (fun v => E v * P v)
      (z * (E u * P u) + E u * deriv P u) u := by
    convert (exteriorAngular_deriv z u).fun_mul ((hP.differentiable one_ne_zero u).hasDerivAt) using 1
    change _ = E u * z * P u + E u * deriv P u
    ring
  have hIntA : IntervalIntegrable (fun u => z * (E u * P u)) volume (-1) 1 :=
    ((hE.mul hP.continuous).const_mul z).intervalIntegrable _ _
  have hIntB : IntervalIntegrable (fun u => E u * deriv P u) volume (-1) 1 :=
    (hE.mul hP.continuous_deriv_one).intervalIntegrable _ _
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hF u) (hIntA.add hIntB)
  have hAtRight : E 1 = Complex.exp (2*z) := by
    change Complex.exp (z * (1 + (↑(1 : ℝ) : ℂ))) = _
    congr 1
    push_cast
    ring
  have hAtLeft : E (-1) = 1 := by norm_num [E]
  have hSplit := hInt
  rw [intervalIntegral.integral_add hIntA hIntB,
    intervalIntegral.integral_const_mul, hAtRight, hAtLeft, one_mul] at hSplit
  change z * exteriorAngularIntegral z P + exteriorAngularIntegral z (deriv P) =
    Complex.exp (2*z) * P 1 - P (-1) at hSplit
  apply (eq_div_iff hz).2
  linear_combination hSplit

/-- At each finite order the lower endpoint contributes exactly the
inverse powers of `z` with the vertex derivatives of the angular
profile. The same formula retains the upper endpoint and the integral
remainder, with their signs. -/
theorem exteriorAngularIntegral_endpoints {P : ℝ → ℂ} (hP : ContDiff ℝ ∞ P)
    {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    exteriorAngularIntegral z P =
      (∑ k ∈ Finset.range n, (-1 : ℂ)^k / z^(k+1) *
        (Complex.exp (2*z) * iteratedDeriv k P 1 - iteratedDeriv k P (-1))) +
        ((-1 : ℂ)^n / z^n) * exteriorAngularIntegral z (iteratedDeriv n P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hD : ContDiff ℝ 1 (iteratedDeriv n P) :=
      (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp (hP.of_le (by simp))).2
    rw [ih, Finset.sum_range_succ, exteriorAngular_step hD hz, ← iteratedDeriv_succ]
    rw [add_assoc]
    congr 1
    simp only [pow_succ]
    field_simp
    ring

end QG.Scalar.Laboratory
