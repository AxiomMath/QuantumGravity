import QG.Scalar.Laboratory.Communication.WorkingSpace.MeterBump
import QG.Boson.Gaussian.Characters

/-! Fourier inversion on the ten pilot coordinates. Translation changes
the coefficient by a phase of modulus one. -/

noncomputable section

open MeasureTheory
open scoped FourierTransform InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel.Lab QG.Boson QG.Scalar.Laboratory

set_option autoImplicit false

/-- The negative sign converts the Gaussian character convention to
the positive phase of Mathlib's inverse Fourier transform. -/
def meterFrequency (ξ : MeterFourierSpace) : Values :=
  -(2 * Real.pi) • ξ.ofLp

theorem meterFrequency_continuous : Continuous meterFrequency :=
  (continuous_const : Continuous (fun _ : MeterFourierSpace => -(2 * Real.pi))).smul
    (PiLp.continuous_ofLp 2 (fun _ : Fin 10 => ℝ))

theorem meterFrequency_coordinate_le (ξ : MeterFourierSpace) (i : Fin 10) :
    |meterFrequency ξ i| ≤ (2 * Real.pi) * ‖ξ‖ := by
  have hp : 0 ≤ 2 * Real.pi := mul_nonneg (by norm_num) Real.pi_pos.le
  change |-(2 * Real.pi) * ξ i| ≤ _
  rw [abs_mul, abs_neg, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i) hp

theorem meterGaussChar_continuous : Continuous (fun p : Values × Values => gaussChar p.1 p.2) := by
  unfold gaussChar
  fun_prop

theorem meterGaussChar_norm (a y : Values) : ‖gaussChar a y‖ = 1 := by
  rw [gaussChar, show -Complex.I * (↑(∑ i, a i * y i : ℝ) : ℂ) =
      Complex.I * (↑(-(∑ i, a i * y i : ℝ)) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal]

/-- The actual translated coefficient on the fixed Euclidean
frequency parameter space. -/
def meterFourierCoeff (f : SchwartzMap MeterFourierSpace ℂ) (z : Values) (ξ : MeterFourierSpace) : ℂ :=
  (𝓕 f) ξ * gaussChar (-meterFrequency ξ) z

theorem meterFourierCoeff_continuous (f : SchwartzMap MeterFourierSpace ℂ) (z : Values) :
    Continuous (meterFourierCoeff f z) :=
  (𝓕 f).continuous.mul (meterGaussChar_continuous.comp
    (meterFrequency_continuous.neg.prodMk continuous_const))

theorem meterFourierCoeff_norm (f : SchwartzMap MeterFourierSpace ℂ) (z : Values) (ξ : MeterFourierSpace) :
    ‖meterFourierCoeff f z ξ‖ = ‖(𝓕 f) ξ‖ := by
  simp only [meterFourierCoeff, norm_mul, meterGaussChar_norm, mul_one]

theorem meterFourierCoeff_integrable (f : SchwartzMap MeterFourierSpace ℂ) (z : Values) :
    Integrable (meterFourierCoeff f z) :=
  ((𝓕 f).integrable (μ := volume)).norm.mono' (meterFourierCoeff_continuous f z).aestronglyMeasurable
    (ae_of_all _ fun ξ => (meterFourierCoeff_norm f z ξ).le)

private theorem meterSchwartz_weighted_norm_integrable (f : SchwartzMap MeterFourierSpace ℂ) (k : ℕ) :
    Integrable (fun ξ : MeterFourierSpace => (1 + ‖ξ‖) ^ k * ‖f ξ‖) := by
  have hi (j : ℕ) := (f.integrable_pow_mul volume j).mul_const ((k.choose j : ℕ) : ℝ)
  have hsum := integrable_finsetSum (Finset.range (k + 1)) (fun j _ => hi j)
  convert hsum using 1
  funext ξ
  rw [add_comm 1, add_pow, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one, mul_right_comm]

/-- Every absolute polynomial moment is exactly independent of the
translation. The bound therefore depends only on the fixed profile. -/
theorem meterFourierCoeff_weighted (f : SchwartzMap MeterFourierSpace ℂ) (z : Values) (k : ℕ) :
    Integrable (fun ξ : MeterFourierSpace => (1 + ‖ξ‖) ^ k * ‖meterFourierCoeff f z ξ‖) ∧
    (∫ ξ : MeterFourierSpace, (1 + ‖ξ‖) ^ k * ‖meterFourierCoeff f z ξ‖) =
      ∫ ξ : MeterFourierSpace, (1 + ‖ξ‖) ^ k * ‖(𝓕 f) ξ‖ := by
  simp_rw [meterFourierCoeff_norm]
  exact ⟨meterSchwartz_weighted_norm_integrable (𝓕 f) k, trivial⟩

private theorem meterInversePhase (ξ : MeterFourierSpace) (y : Values) :
    Complex.exp ((↑(2 * Real.pi * ⟪ξ, (WithLp.toLp 2 y : MeterFourierSpace)⟫_ℝ) : ℂ) * Complex.I) =
      gaussChar (meterFrequency ξ) y := by
  rw [gaussChar, PiLp.inner_apply]
  congr 1
  simp only [meterFrequency, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
    RCLike.inner_apply', RCLike.conj_to_real]
  push_cast
  ring

private theorem meterGaussChar_sub (a y z : Values) :
    gaussChar a (y - z) = gaussChar (-a) z * gaussChar a y := by
  simp only [gaussChar, Pi.sub_apply, Pi.neg_apply, mul_sub, Finset.sum_sub_distrib,
    neg_mul, Finset.sum_neg_distrib, Complex.ofReal_sub, Complex.ofReal_neg, ← Complex.exp_add]
  congr 1
  ring

theorem meterFourierCoeff_inversion (f : SchwartzMap MeterFourierSpace ℂ) (z y : Values) :
    f (WithLp.toLp 2 (y - z)) =
      ∫ ξ : MeterFourierSpace, meterFourierCoeff f z ξ * gaussChar (meterFrequency ξ) y := by
  have h := DFunLike.congr_fun
    (FourierTransform.fourierInv_fourier_eq (F := SchwartzMap MeterFourierSpace ℂ) f)
      (WithLp.toLp 2 (y - z))
  change ((𝓕⁻ (𝓕 f) : SchwartzMap MeterFourierSpace ℂ) : MeterFourierSpace → ℂ)
    (WithLp.toLp 2 (y - z)) = f _ at h
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
  rw [← h]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by
    change Complex.exp ((↑(2 * Real.pi * ⟪ξ, (WithLp.toLp 2 (y - z) : MeterFourierSpace)⟫_ℝ) : ℂ) *
      Complex.I) • (𝓕 f) ξ = meterFourierCoeff f z ξ * gaussChar (meterFrequency ξ) y
    rw [meterInversePhase, meterGaussChar_sub, meterFourierCoeff, smul_eq_mul]
    ring

theorem labOpeningAngleSin_fourier {n : ℕ} (hn : 0 < n) (S : ℝ) (tag : ℤ) (t : ℝ) (y : Values) :
    labOpeningAngleSin n S tag t y =
      ∫ ξ : MeterFourierSpace, meterFourierCoeff (meterSinBump n hn) (meterCenter n S tag t) ξ *
        gaussChar (meterFrequency ξ) y := by
  rw [← meterSinBump_translate hn, meterFourierCoeff_inversion]

theorem labOpeningAngleCos_sub_one_fourier {n : ℕ} (hn : 0 < n) (S : ℝ) (tag : ℤ) (t : ℝ) (y : Values) :
    labOpeningAngleCos n S tag t y - 1 =
      ∫ ξ : MeterFourierSpace, meterFourierCoeff (meterCosBump n hn) (meterCenter n S tag t) ξ *
        gaussChar (meterFrequency ξ) y := by
  rw [← meterCosBump_translate hn, meterFourierCoeff_inversion]

end QG.Scalar.Measurements.Laboratory
