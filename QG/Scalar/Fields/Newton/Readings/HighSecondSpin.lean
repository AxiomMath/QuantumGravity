import QG.Scalar.Fields.Newton.Readings.HighSecondSpinSlope
import QG.Scalar.Fields.Newton.Readings.HighSecond
import QG.Scalar.Fields.Newton.Spin.NewtonSpinInsert

/-! The degree-two evaluation of the represented spin differential. -/

noncomputable section

open Filter
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

/-- The two pure insertions and the mixed insertion have exactly the
coefficient of the second scalar derivative on the ordinary label line. -/
theorem high_second_spin_pair (u : ℝ) (v g : Amp)
    (a : NewtonSpin 0) (b : NewtonSpin 1) (d : NewtonSpin 2)
    (P : NewtonSpin 1 →L[ℂ] NewtonSpin 2) (hP : P b = (2:ℂ) • d)
    (A : NewtonSpin 0 →L[ℂ] NewtonSpin 2)
    (B : NewtonSpin 1 →L[ℂ] NewtonSpin 1)
    (D : NewtonSpin 2 →L[ℂ] NewtonSpin 0)
    (h : pairAmp g v = (-Complex.I) * (u:ℂ)^2 *
      ⟪P.adjoint (A a + D.adjoint a) + (B + B.adjoint) b, b⟫_ℂ) :
    2 * (pairAmp v g).im =
      4*u^2 * (⟪d, A a⟫_ℂ + ⟪b, B b⟫_ℂ + ⟪a, D d⟫_ℂ).re := by
  have hA : ⟪A a, d⟫_ℂ = conj ⟪d, A a⟫_ℂ := (inner_conj_symm _ _).symm
  have hB : ⟪B b, b⟫_ℂ = conj ⟪b, B b⟫_ℂ := (inner_conj_symm _ _).symm
  rw [← pair_conj g v,Complex.conj_im,h]
  rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, hP,
    inner_smul_right, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    add_apply,inner_add_left,ContinuousLinearMap.adjoint_inner_left,hA,hB]
  simp only [neg_mul, Complex.neg_im, neg_neg, Complex.I_mul_im, mul_assoc,
    ← Complex.ofReal_pow, Complex.add_re, Complex.conj_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]
  norm_num
  ring

end QG.Scalar.Fields
