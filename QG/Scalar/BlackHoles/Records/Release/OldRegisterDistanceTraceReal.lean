import QG.Scalar.BlackHoles.Records.Release.OldRegisterDistanceKernel

/-! Hermitian symmetry after the smooth radial-kernel truncation. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate FourierTransform

namespace QG.Scalar.Records.OldRegister

private theorem distanceFourier_phase_conj (x ξ : ℝ) :
    conj (Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I)) =
      Complex.exp (↑(-2 * Real.pi * (-x) * ξ) * Complex.I) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    ← neg_mul, ← Complex.ofReal_neg]
  have h : -(-2 * Real.pi * x * ξ) = -2 * Real.pi * (-x) * ξ := by ring
  rw [h]

private theorem distanceFourier_conj_of_real (g : ℝ → ℝ) (ξ : ℝ) :
    conj (𝓕 (fun x => (g x : ℂ)) ξ) = 𝓕 (fun x => (g x : ℂ)) (-ξ) := by
  simp only [Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal,
    distanceFourier_phase_conj]
  have h : -2 * Real.pi * (-x) * ξ = -2 * Real.pi * x * (-ξ) := by ring
  rw [h]

private theorem distanceKernelBase_hermitian (v : ℝ) :
    conj (distanceKernelBase v) = distanceKernelBase (-v) := by
  rw [distanceKernelBase_inverse, Real.fourierInv_eq_fourier_neg,
    Real.fourierInv_eq_fourier_neg, distanceFourier_conj_of_real]

theorem distanceKernelTruncated_hermitian (R v : ℝ) :
    conj (distanceKernelTruncated R v) = distanceKernelTruncated R (-v) := by
  have hv : 2 * (-v) / Guard.mesh R = -(2 * v / Guard.mesh R) := by ring
  rw [distanceKernelTruncated, distanceKernelTruncated, hv, distanceCutoff_even]
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal,
    distanceKernel, distanceKernelBase_hermitian, mul_neg]

theorem distanceKernelTruncated_fourier_real (_hR : 0 < R) (ξ : ℝ) :
    conj (𝓕 (distanceKernelTruncated R) ξ) = 𝓕 (distanceKernelTruncated R) ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
  let integrand (v : ℝ) :=
    Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • distanceKernelTruncated R v
  calc
    _ = ∫ v : ℝ, integrand (-v) := by
      apply integral_congr_ae
      filter_upwards [] with v
      simp only [integrand, smul_eq_mul, map_mul, distanceFourier_phase_conj,
        distanceKernelTruncated_hermitian]
    _ = ∫ v : ℝ, integrand v := integral_neg_eq_self integrand volume
    _ = _ := rfl

end QG.Scalar.Records.OldRegister
