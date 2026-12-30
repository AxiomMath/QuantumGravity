import QG.ScalarModel.Histories
import QG.Boson.Products

/-! Cancellation of the infrared weights in the Hamiltonian derivative of
the complex amplitude pairing. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private theorem toAmp_vectorField_pair (c : Constants) (g w : Amp) :
    pairAmp (toAmp c (vectorField g)) (toAmp c w) =
      Complex.I * (c.hbar⁻¹ : ℝ) * pairAmp g w := by
  unfold pairAmp
  rw [← integral_const_mul]
  apply integral_congr_ae
  have hzero : ∀ᵐ k : Space3 ∂volume, k ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hzero] with k hk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let q : ℝ := Real.sqrt (c.hbar * ‖k‖)
  have hkn : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  have hq : (q : ℂ) ^ 2 = (c.hbar : ℂ) * (‖k‖ : ℂ) := by
    exact_mod_cast Real.sq_sqrt (mul_nonneg c.quantum.le (norm_nonneg k))
  have hcancel : (q : ℂ)⁻¹ * (q : ℂ)⁻¹ * (‖k‖ : ℂ) = (c.hbar : ℂ)⁻¹ := by
    rw [← pow_two, inv_pow, hq, mul_inv_rev]
    calc
      _ = (c.hbar : ℂ)⁻¹ * ((‖k‖ : ℂ)⁻¹ * (‖k‖ : ℂ)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hkn, mul_one]
  change conj ((q⁻¹ : ℝ) • (-Complex.I * (‖k‖ : ℂ) * g k i)) * ((q⁻¹ : ℝ) • w k i) =
    Complex.I * (c.hbar⁻¹ : ℝ) * (conj (g k i) * w k i)
  simp only [Complex.real_smul, map_mul, map_neg, map_inv₀, Complex.conj_I, neg_neg, Complex.conj_ofReal,
    Complex.ofReal_inv]
  calc
    _ = Complex.I * ((q : ℂ)⁻¹ * (q : ℂ)⁻¹ * ‖k‖) * (conj (g k i) * w k i) := by ring
    _ = _ := by rw [hcancel]

/-- The infrared-weighted symplectic pairing against a Hamiltonian
velocity equals the physical real pairing divided by `c.hbar`. -/
theorem toAmp_vectorField_pair_im (c : Constants) (g w : Amp) :
    (pairAmp (toAmp c (vectorField g)) (toAmp c w)).im = c.hbar⁻¹ * (pairAmp g w).re := by
  rw [toAmp_vectorField_pair]
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_add]

theorem toAmp_pair_vectorField_im (c : Constants) (v g : Amp) :
    (pairAmp (toAmp c v) (toAmp c (vectorField g))).im = -(c.hbar⁻¹ * (pairAmp g v).re) := by
  rw [← QG.Boson.pair_conj, Complex.conj_im, toAmp_vectorField_pair_im]

end QG.Scalar.Geometry.Dirichlet
