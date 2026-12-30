import QG.Scalar.Geometry.CalibrationNative.NativeGaussianMoments
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! The normalization and covariance of the mesh Gaussian used in the
middle coherent diagonal. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace QG.Scalar.Fields

set_option maxHeartbeats 600000

open ScalarModel QG.Scalar.Geometry.NativeAntiWickCoherent QG.Scalar.Geometry.NativeGaussianMoments
open private density_measurable integral_profile integrable_profile gaussian_integrable_sq from
  QG.Scalar.Geometry.CalibrationNative.NativeGaussianMoments

variable (P : DS.Modes)

private theorem regularTraceGaussian_charFun (t : MeshSpace P) :
    charFun (gaussian P) t = Complex.exp (- (‖t‖ : ℂ) ^ 2 / 4) := by
  rw [charFun_apply, gaussian, integral_withDensity_eq_integral_smul (density_measurable P)]
  have hDim : Module.finrank ℝ (MeshSpace P) = 2 * P.d := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (MeshSpace P), Complex.finrank_real_complex,
      finrank_euclideanSpace_fin]
  let g (v : MeshSpace P) := Complex.exp (- (‖v‖ : ℂ) ^ 2 + Complex.I * (⟪t, v⟫_ℝ : ℂ))
  have hMass : (∫ v : MeshSpace P, g v) =
      (Real.pi : ℂ) ^ P.d * Complex.exp (- (‖t‖ : ℂ) ^ 2 / 4) := by
    unfold g
    have hFourier := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
      (b := (1 : ℂ)) (by norm_num : 0 < (1 : ℂ).re) Complex.I t
    rw [hDim] at hFourier
    push_cast at hFourier
    rw [show (2 * (P.d : ℂ) / 2) = (P.d : ℂ) by ring, Complex.cpow_natCast] at hFourier
    simpa only [neg_one_mul, div_one, Complex.I_sq, mul_one] using hFourier
  have hPoint (v : MeshSpace P) :
      (density P v : ℝ) • Complex.exp ((⟪v, t⟫_ℝ : ℂ) * Complex.I) =
        ((Real.pi : ℂ) ^ P.d)⁻¹ * g v := by
    change (profile P 1 v / Real.pi ^ P.d) •
      Complex.exp ((⟪v, t⟫_ℝ : ℂ) * Complex.I) = _
    rw [real_inner_comm t v, mul_comm (⟪t, v⟫_ℝ : ℂ), Complex.real_smul]
    dsimp only [g, profile]
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_exp, div_eq_mul_inv,
      mul_comm _ ((Real.pi : ℂ) ^ P.d)⁻¹, mul_assoc, ← Complex.exp_add]
    push_cast
    rw [neg_one_mul]
  change (∫ v : MeshSpace P, (density P v : ℝ) • Complex.exp ((⟪v, t⟫_ℝ : ℂ) * Complex.I)) = _
  simp_rw [hPoint, integral_const_mul, hMass]
  have hPi : (Real.pi : ℂ) ^ P.d ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [← mul_assoc, inv_mul_cancel₀ hPi, one_mul]

private theorem regularTraceGaussian_covariance :
    covarianceBilin (gaussian P) = (1 / 2 : ℝ) • innerSL ℝ := by
  let Q : MeshSpace P →L[ℝ] MeshSpace P →L[ℝ] ℝ := (1 / 2 : ℝ) • innerSL ℝ
  have hQ : Q.toBilinForm.IsPosSemidef := by
    refine ⟨⟨fun x y => ?_⟩, ⟨fun x => ?_⟩⟩
    · change (1 / 2 : ℝ) * ⟪x, y⟫_ℝ = (1 / 2 : ℝ) * ⟪y, x⟫_ℝ
      rw [real_inner_comm x y]
    · change 0 ≤ (1 / 2 : ℝ) * ⟪x, x⟫_ℝ
      rw [real_inner_self_eq_norm_sq]
      positivity
  have hChar (t : MeshSpace P) :
      charFun (gaussian P) t = Complex.exp ((⟪t, 0⟫_ℝ : ℂ) * Complex.I - (Q t t : ℂ) / 2) := by
    rw [regularTraceGaussian_charFun]
    change _ = Complex.exp ((⟪t, 0⟫_ℝ : ℂ) * Complex.I -
      (↑((1 / 2 : ℝ) * ⟪t, t⟫_ℝ) : ℂ) / 2)
    congr 1
    rw [inner_zero_right, real_inner_self_eq_norm_sq]
    push_cast
    ring
  exact (gaussian_charFun_congr 0 Q hQ hChar).2.symm

private theorem regularTraceGaussian_coordinate_second (u v : MeshSpace P) :
    (∫ ξ, ⟪u, ξ⟫_ℝ * ⟪v, ξ⟫_ℝ ∂gaussian P) = (1 / 2 : ℝ) * ⟪u, v⟫_ℝ := by
  have hSq : MemLp id 2 (gaussian P) := by
    apply (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).2
    exact gaussian_integrable_sq P
  have hCov := congrArg (fun Q : MeshSpace P →L[ℝ] MeshSpace P →L[ℝ] ℝ => Q u v)
    (regularTraceGaussian_covariance P)
  change covarianceBilin (gaussian P) u v = (1 / 2 : ℝ) * ⟪u, v⟫_ℝ at hCov
  simpa only [covarianceBilin_apply hSq, id_eq, gaussian_mean, sub_zero] using hCov

private theorem regularTraceGaussian_even (g : MeshSpace P → ℝ) :
    (∫ ξ, g (-ξ) ∂gaussian P) = ∫ ξ, g ξ ∂gaussian P := by
  simp only [gaussian, integral_withDensity_eq_integral_smul (density_measurable P)]
  let G (ξ : MeshSpace P) := (density P ξ : ℝ) • g ξ
  have h (ξ : MeshSpace P) : (density P ξ : ℝ) • g (-ξ) = G (-ξ) := by
    simp [G, density, profile, norm_neg]
  change (∫ ξ : MeshSpace P, (density P ξ : ℝ) • g (-ξ)) = ∫ ξ, G ξ
  simp_rw [h]
  exact integral_neg_eq_self G volume

theorem regularTraceGaussian_fourth :
    Integrable (fun ξ : MeshSpace P => ‖ξ‖ ^ 4) (gaussian P) ∧
      (∫ ξ : MeshSpace P, ‖ξ‖ ^ 4 ∂gaussian P) ≤
        8 * Real.exp 1 * ((P.d : ℝ) + 1) ^ 2 := by
  let m : ℝ := (P.d : ℝ) + 1
  let δ : ℝ := (2 * m)⁻¹
  let b : ℝ := 1 - δ
  have hm : 1 ≤ m := by dsimp [m]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hm₀ : 0 < m := zero_lt_one.trans_le hm
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 / 2 := by
    rw [show δ = 1 / (2 * m) from one_div _ |>.symm]
    exact (div_le_iff₀ (show 0 < 2 * m by positivity)).2 (by linarith)
  have hb : 0 < b := by dsimp [b]; linarith
  have hScale : b⁻¹ ≤ 1 + m⁻¹ := by
    apply (inv_le_iff_one_le_mul₀ hb).2
    have hMul : δ * (2 * m) = 1 := inv_mul_cancel₀ (by positivity)
    have hInv : m⁻¹ * m = 1 := inv_mul_cancel₀ hm₀.ne'
    have hProd : (1 + m⁻¹) * b * m = m + 1 - δ * (m + 1) := by
      linear_combination (1 - δ) * hInv
    rw [← mul_le_mul_iff_left₀ hm₀, one_mul, hProd]
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hm)]
  have hbpow : (b⁻¹) ^ P.d ≤ Real.exp 1 := by
    calc
      _ ≤ (Real.exp m⁻¹) ^ P.d :=
        pow_le_pow_left₀ (inv_nonneg.mpr hb.le)
          (hScale.trans (by simpa only [add_comm] using Real.add_one_le_exp m⁻¹)) _
      _ = Real.exp ((P.d : ℝ) * m⁻¹) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by
        rw [← div_eq_mul_inv, div_le_one hm₀]
        dsimp [m]
        linarith)
  have hPoint (ξ : MeshSpace P) :
      ‖ξ‖ ^ 4 * profile P 1 ξ ≤ (8 * m ^ 2) * profile P b ξ := by
    let t := δ * ‖ξ‖ ^ 2
    have ht : 0 ≤ t := by positivity
    have hE := Real.pow_div_factorial_le_exp t ht 2
    norm_num [Nat.factorial] at hE
    have hT : (2 * m) * t = ‖ξ‖ ^ 2 := by
      dsimp [t, δ]
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have hPow : ‖ξ‖ ^ 4 ≤ (8 * m ^ 2) * Real.exp t := by
      have hScaled := mul_le_mul_of_nonneg_left hE (show 0 ≤ 8 * m ^ 2 by positivity)
      have hRearrange : (8 * m ^ 2) * (t ^ 2 / 2) = ‖ξ‖ ^ 4 := by
        calc
          _ = ((2 * m) * t) ^ 2 := by ring
          _ = _ := by rw [hT]; ring
      rwa [hRearrange] at hScaled
    refine (mul_le_mul_of_nonneg_right hPow (Real.exp_pos _).le).trans_eq ?_
    unfold profile
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    dsimp [t, b]
    ring
  let g (ξ : MeshSpace P) := ‖ξ‖ ^ 4 * profile P 1 ξ
  have hUpper : Integrable (fun ξ => (8 * m ^ 2) * profile P b ξ) :=
    (integrable_profile P hb).const_mul _
  have hg : Integrable g := by
    apply hUpper.mono' (by unfold g profile; fun_prop)
    exact ae_of_all _ fun ξ => by
      rw [Real.norm_of_nonneg (by unfold g profile; positivity)]
      exact hPoint ξ
  have hg' :
      Integrable (fun ξ : MeshSpace P => (density P ξ : ℝ) • ‖ξ‖ ^ 4) := by
    convert hg.div_const (Real.pi ^ P.d) using 1
    funext ξ
    change (profile P 1 ξ / Real.pi ^ P.d) * ‖ξ‖ ^ 4 = g ξ / Real.pi ^ P.d
    unfold g
    ring
  constructor
  · exact (integrable_withDensity_iff_integrable_coe_smul (density_measurable P)).2 hg'
  · rw [gaussian, integral_withDensity_eq_integral_smul (density_measurable P)]
    have hEq (ξ : MeshSpace P) : (density P ξ : ℝ) • ‖ξ‖ ^ 4 = g ξ / Real.pi ^ P.d := by
      change (profile P 1 ξ / Real.pi ^ P.d) * ‖ξ‖ ^ 4 = g ξ / Real.pi ^ P.d
      unfold g
      ring
    change (∫ ξ : MeshSpace P, (density P ξ : ℝ) • ‖ξ‖ ^ 4) ≤ _
    simp_rw [hEq, integral_div]
    have hInt := integral_mono hg hUpper hPoint
    rw [integral_const_mul, integral_profile P hb] at hInt
    refine (div_le_div_of_nonneg_right hInt (by positivity)).trans ?_
    rw [mul_div_assoc, ← div_pow, div_div, mul_comm b, ← div_div, div_self Real.pi_ne_zero, one_div]
    calc
      _ ≤ (8 * m ^ 2) * Real.exp 1 := mul_le_mul_of_nonneg_left hbpow (by positivity)
      _ = _ := by dsimp [m]; ring

end QG.Scalar.Fields
