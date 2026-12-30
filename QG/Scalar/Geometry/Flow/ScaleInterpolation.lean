import QG.Scalar.Geometry.Flow.ScaleLimit

/-! Interpolation of the Fourier-weight norms for smooth amplitudes. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Boson QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

private theorem pair_xWeight_square (m : ℕ) (y : Amp) :
    pairAmp (xWeight m y) (xWeight m y) = pairAmp (xWeight (2 * m) y) y := by
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun k => Finset.sum_congr rfl fun i _ => ?_
  simp only [xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
    two_mul, pow_add, Complex.ofReal_mul]
  ring

private theorem xNorm_interp_two {m : ℕ} {y : Amp} (hy : SmoothEnergy y) :
    xNorm m y ^ 2 ≤ normAmp y * xNorm (2 * m) y := by
  have hy₀ := (amplitude_norm_of_order (hy 0)).1
  have hC := (Complex.abs_re_le_norm _).trans (pair_bound (hy (2 * m)) hy₀)
  rw [← pair_xWeight_square, pair_norm_sq (hy m), ← Complex.ofReal_pow, Complex.ofReal_re,
    abs_of_nonneg (sq_nonneg _), mul_comm] at hC
  exact hC

/-- Two applications of Cauchy–Schwarz give the quarter-order interpolation
bound, with constant one in the physical Fourier norms. -/
theorem xNorm_interp_four {m : ℕ} {y : Amp} (hy : SmoothEnergy y) :
    xNorm m y ^ 4 ≤ normAmp y ^ 3 * xNorm (4 * m) y := by
  have h₁ := xNorm_interp_two (m := m) hy
  have h₂ := xNorm_interp_two (m := 2 * m) hy
  rw [show 2 * (2 * m) = 4 * m by omega] at h₂
  calc
    _ = (xNorm m y ^ 2) ^ 2 := by ring
    _ ≤ (normAmp y * xNorm (2 * m) y) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h₁ _
    _ = normAmp y ^ 2 * xNorm (2 * m) y ^ 2 := mul_pow _ _ _
    _ ≤ normAmp y ^ 2 * (normAmp y * xNorm (4 * m) y) := mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = _ := by ring

end QG.Scalar.Geometry.Dirichlet
