import QG.Scalar.Measurements.Area.Exterior.AreaExteriorVertexCancellation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Radial integration by parts for the outgoing endpoint of the null angular integral. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Laboratory

private def radialOscillation (z : ℂ) (F : ℝ → ℂ) :=
  ∫ r : ℝ, Complex.exp (z * (r : ℂ)) * F r

private theorem radialOscillation_step {F : ℝ → ℂ} (hF : ContDiff ℝ 1 F)
    (hK : HasCompactSupport F) (z : ℂ) :
    z * radialOscillation z F = -radialOscillation z (deriv F) := by
  let E (r : ℝ) := Complex.exp (z * (r : ℂ))
  have hEd (r : ℝ) : HasDerivAt E (E r * z) r := by
    simpa only [Complex.ofReal_one, mul_one] using
      ((((hasDerivAt_id' r).ofReal_comp).const_mul z).cexp)
  have hE : Continuous E := continuous_iff_continuousAt.mpr fun r => (hEd r).continuousAt
  have hD (r : ℝ) : HasDerivAt (fun r => E r * F r)
      (z * (E r * F r) + E r * deriv F r) r := by
    convert (hEd r).fun_mul ((hF.differentiable one_ne_zero r).hasDerivAt) using 1
    ring
  have hA : Integrable (fun r => E r * F r) :=
    (hE.mul hF.continuous).integrable_of_hasCompactSupport hK.mul_left
  have hB : Integrable (fun r => E r * deriv F r) :=
    (hE.mul hF.continuous_deriv_one).integrable_of_hasCompactSupport hK.deriv.mul_left
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hD ((hA.const_mul z).add hB) hA
  rw [integral_add (hA.const_mul z) hB, integral_const_mul, add_eq_zero_iff_eq_neg] at h
  exact h

private theorem radialOscillation_iterated {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hK : HasCompactSupport F) (z : ℂ) (s : ℕ) :
    z^s * radialOscillation z F = (-1 : ℂ)^s * radialOscillation z (iteratedDeriv s F) := by
  have hSupport (j : ℕ) : HasCompactSupport (iteratedDeriv j F) := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using hK
    | succ j ih => simpa only [iteratedDeriv_succ] using ih.deriv
  induction s with
  | zero => simp
  | succ s ih =>
    have hD : ContDiff ℝ 1 (iteratedDeriv s F) :=
      (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp (hF.of_le (by simp))).2
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, mul_comm z ((-1 : ℂ)^s), mul_assoc,
      radialOscillation_step hD (hSupport s), pow_succ, iteratedDeriv_succ]
    ring

/-- The outgoing exponential on the original radial Lebesgue line
earns any fixed number of inverse frequency powers at the cost of
that many radial derivatives in L¹. -/
theorem exteriorRadialOscillation_norm {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hK : HasCompactSupport F) (a : ℝ) (s : ℕ) :
    |a|^s * ‖∫ r, Complex.exp (Complex.I * (a * r : ℝ)) * F r‖ ≤
      ∫ r, ‖iteratedDeriv s F r‖ := by
  let z := Complex.I * (a : ℂ)
  have h := congrArg norm (radialOscillation_iterated hF hK z s)
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h
  have hZ : ‖z‖ = |a| := by simp [z, Real.norm_eq_abs]
  rw [hZ] at h
  rw [show (∫ r, Complex.exp (Complex.I * (a * r : ℝ)) * F r) = radialOscillation z F from by
    unfold radialOscillation
    simp only [Complex.ofReal_mul, z, mul_assoc]]
  rw [h]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  exact ae_of_all _ fun r => by
    have hz : z * (r : ℂ) = Complex.I * (↑(a*r) : ℂ) := by
      simp only [Complex.ofReal_mul, z, mul_assoc]
    change ‖Complex.exp (z * (r : ℂ)) * iteratedDeriv s F r‖ = _
    rw [hz, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

end QG.Scalar.Laboratory
