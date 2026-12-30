import QG.Oscillator.Schwartz
import QG.Oscillator.Schrodinger
import QG.Recognition.Total
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! The normalized Schrödinger vacuum in the ordinary Weyl convention. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Geometry.PriorGaussian

open ScalarModel Oscillator

variable {n : ℕ}

private abbrev half : ℝ := 1 / 2

private def rawVacuum : Osc n :=
  (schwartzRealize (show 0 < half by norm_num) (1 : CorePoly n)).toLp 2 volume

private theorem rawVacuum_ae : ∀ᵐ x ∂volume, (rawVacuum : Osc n) x = Real.exp (-‖x‖ ^ 2) := by
  filter_upwards [(schwartzRealize (show 0 < half by norm_num) (1 : CorePoly n)).coeFn_toLp
    (p := 2) (μ := volume)] with x hx
  rw [rawVacuum, hx, schwartzRealize_apply, realize_one, gaussian]
  norm_num

theorem rawVacuum_ne : (rawVacuum : Osc n) ≠ 0 := by
  intro h
  have hz := Lp.eq_zero_iff_ae_eq_zero.mp h
  have he : ∀ᵐ x : Coord n ∂volume, False := by
    filter_upwards [rawVacuum_ae (n := n), hz] with x hx hz'
    exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _) (hx.symm.trans (hz' : rawVacuum x = 0))
  have hv : (volume : Measure (Coord n)) = 0 := by simpa using he
  exact (Measure.measure_univ_ne_zero.mpr (inferInstance : NeZero (volume : Measure (Coord n))).out) (by simp [hv])

/-- The normalized vacuum for the ordinary Weyl labels (q+ip). -/
def oscillatorVacuum : Osc n := (‖(rawVacuum : Osc n)‖⁻¹ : ℝ) • rawVacuum

@[simp] theorem oscillatorVacuum_norm : ‖(oscillatorVacuum : Osc n)‖ = 1 := by
  rw [oscillatorVacuum, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr rawVacuum_ne)]

private theorem gaussian_shift (q x : Coord n) :
    ‖x‖ ^ 2 + ‖x - q‖ ^ 2 = 2 * ‖x - half • q‖ ^ 2 + ‖q‖ ^ 2 / 2 := by
  simp only [norm_sub_sq (𝕜 := ℝ), norm_smul, real_inner_smul_right, Real.norm_of_nonneg
    (show 0 ≤ half by norm_num), half, RCLike.re_to_real]
  ring

private def vacuumKernel (p : Coord n) (x : Coord n) : ℂ :=
  Complex.exp (-(2 : ℂ) * (‖x‖ : ℂ)^2 + 2 * Complex.I * (⟪p,x⟫_ℝ : ℂ))

private theorem integral_vacuumKernel (p : Coord n) :
    (∫ x, vacuumKernel p x) =
      ((Real.pi : ℂ) / 2) ^ (Module.finrank ℝ (Coord n) / 2 : ℂ) *
        Complex.exp (-(‖p‖ : ℂ)^2 / 2) := by
  have he := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (V := Coord n) (b := (2 : ℂ)) (by norm_num) (2 * Complex.I) p
  change (∫ x, _) = _ at he
  rw [show (2 * Complex.I) ^ 2 = -4 by linear_combination 4 * Complex.I_sq] at he
  unfold vacuumKernel
  rw [he]
  congr 2
  ring

private theorem rawVacuum_characteristic (q p : Coord n) :
    ⟪rawVacuum, weylCoord half q p rawVacuum⟫_ℂ =
      ((Real.pi : ℂ) / 2) ^ (Module.finrank ℝ (Coord n) / 2 : ℂ) *
        Complex.exp (-((‖q‖ : ℂ)^2 + (‖p‖ : ℂ)^2) / 2) := by
  have hq := Filter.EventuallyEq.comp_tendsto (rawVacuum_ae (n := n))
    (measurePreserving_sub_right volume q).quasiMeasurePreserving.tendsto_ae
  rw [L2.inner_def]
  calc
    _ = ∫ x, Complex.exp (-(‖q‖ : ℂ)^2 / 2) * vacuumKernel p (x - half • q) := by
      apply integral_congr_ae
      filter_upwards [rawVacuum_ae (n := n), weylCoord_apply half q p rawVacuum,hq]
        with x hx hw hq'
      have hq'' : (rawVacuum : Osc n) (x - q) = Real.exp (-‖x - q‖ ^ 2) := hq'
      rw [RCLike.inner_apply, hx, hw,hq'', Complex.conj_ofReal, vacuumKernel,
        Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_add]
      congr 1
      have hs := congrArg (fun r : ℝ => (r : ℂ)) (gaussian_shift q x)
      push_cast at hs ⊢
      unfold half at *
      rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
      norm_num at *
      linear_combination -hs
    _ = _ := by
      rw [integral_const_mul, (measurePreserving_sub_right volume (half • q)).integral_comp
        (Homeomorph.subRight (half • q)).measurableEmbedding, integral_vacuumKernel]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      ring

/-- Lebesgue representatives of the normalized oscillator vacuum. -/
theorem oscillatorVacuum_ae :
    ∀ᵐ x ∂volume, (oscillatorVacuum : Osc n) x =
      (‖(rawVacuum : Osc n)‖⁻¹ * Real.exp (-‖x‖ ^ 2) : ℝ) := by
  have he : (oscillatorVacuum : Osc n) = ((‖(rawVacuum : Osc n)‖⁻¹ : ℝ) : ℂ) • rawVacuum :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  rw [he]
  filter_upwards [Lp.coeFn_smul (((‖(rawVacuum : Osc n)‖⁻¹ : ℝ) : ℂ)) rawVacuum,
    rawVacuum_ae (n := n)] with x hx hx'
  rw [hx, Pi.smul_apply, hx', smul_eq_mul, Complex.ofReal_mul]

/-- The oscillator vacuum has a strictly positive Gaussian representative. -/
theorem oscillatorVacuum_gaussian :
    ∃ A : ℝ, 0 < A ∧ ∀ᵐ x ∂volume, (oscillatorVacuum : Osc n) x =
      (A * Real.exp (-‖x‖ ^ 2) : ℝ) :=
  ⟨_, inv_pos.mpr (norm_pos_iff.mpr rawVacuum_ne), oscillatorVacuum_ae⟩

/-- The ordinary Weyl characteristic has unit covariance on both
Euclidean coordinate blocks, integrated over finite-dimensional Lebesgue measure. -/
theorem oscillatorVacuum_characteristic (q p : Coord n) :
    ⟪oscillatorVacuum, weylCoord half q p oscillatorVacuum⟫_ℂ =
      Complex.exp (-((‖q‖ : ℂ)^2 + (‖p‖ : ℂ)^2) / 2) := by
  have h0 := rawVacuum_characteristic (0 : Coord n) (0 : Coord n)
  rw [weylCoord_zero, inner_self_eq_norm_sq_to_K] at h0
  simp only [norm_zero, Complex.ofReal_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    add_zero, neg_zero, zero_div, Complex.exp_zero, mul_one] at h0
  have hV : (oscillatorVacuum : Osc n) =
      ((‖(rawVacuum : Osc n)‖ : ℂ)⁻¹) • rawVacuum := by
    rw [oscillatorVacuum, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_inv]
    rfl
  rw [hV, map_smul, inner_smul_left, inner_smul_right, rawVacuum_characteristic, ← h0]
  simp only [map_inv₀, Complex.conj_ofReal]
  have hn : (‖(rawVacuum : Osc n)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr rawVacuum_ne)
  field_simp
  rfl

end QG.Scalar.Geometry.PriorGaussian
