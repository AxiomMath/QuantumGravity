import QG.Scalar.Fields.Operators.PlaneVacuum

/-! A quantitative ground-space estimate from the paired Gaussian lower bound. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Approximation QG.Scalar.Fields
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private packet packet_int factor from QG.Scalar.Fields.Operators.PlaneVacuum

set_option autoImplicit false

private theorem stationGaussianGround_finrank (n : ℕ) :
    Module.finrank ℝ (PhaseSpace n) = 2 * n := by
  rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod]
  simp [two_mul]

private def stationGaussianGround_quarter (n : ℕ) : PhaseSpace n ≃ₗᵢ[ℝ] PhaseSpace n where
  toLinearEquiv :=
    { toLinearMap := quarter
      invFun := fun a => -(quarter a)
      left_inv := fun a => by change -(quarter (quarter a)) = a; rw [quarter_sq, neg_neg]
      right_inv := fun a => by change quarter (-(quarter a)) = a; rw [map_neg, quarter_sq, neg_neg] }
  norm_map' := quarter_norm

private theorem stationGaussianGround_bernoulli {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    1 - (n : ℝ) * d ≤ ((1 + d)⁻¹) ^ n := by
  have hDen : 0 < 1 + d := by positivity
  have hFracLe : d / (1 + d) ≤ d := by
    apply (div_le_iff₀ hDen).mpr
    nlinarith [sq_nonneg d]
  have hInv : (1 + d)⁻¹ = 1 - d / (1 + d) := by
    field_simp [hDen.ne']
    ring
  have hTwo : -2 ≤ -(d / (1 + d)) := by
    have : d / (1 + d) ≤ 1 := (div_le_iff₀ hDen).mpr (by linarith)
    linarith
  rw [hInv, sub_eq_add_neg]
  exact (by
    rw [mul_neg, ← sub_eq_add_neg]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hFracLe (Nat.cast_nonneg n)) _ :
    1 - (n : ℝ) * d ≤ 1 + (n : ℝ) * -(d / (1 + d))).trans (one_add_mul_le_pow hTwo n)

/-- A Gaussian lower bound on the sum of two quarter-related real
coefficients bounds the squared distance to the ground space. -/
theorem stationGaussianGround {H : Hilbert} {n : ℕ} (A : PlaneAction H n)
    (x : H.E) (hx : ‖x‖ = 1) {d : ℝ} (hd : 0 ≤ d)
    (hPair : ∀ a : PhaseSpace n,
      2 * Real.exp (-(1 + 2 * d) * temp 1 * ‖a‖ ^ 2) ≤
        (⟪x, A.W a x⟫_ℂ).re + (⟪x, A.W (quarter a) x⟫_ℂ).re) :
    ∃ v : A.spectator.E, ‖x - A.includeGround v‖ ^ 2 ≤ (n : ℝ) * d := by
  let C : ℝ := (Real.pi / (2 * temp 1)) ^ n
  have hTemp : 0 < temp 1 := temp_pos one_pos
  have hC : 0 < C := by dsimp [C]; positivity
  have hDegree : ((Module.finrank ℝ (PhaseSpace n) : ℕ) : ℂ) / 2 = (n : ℂ) := by
    rw [stationGaussianGround_finrank]
    push_cast
    ring
  have hVolume : gVolume 1 n = (C : ℂ) := by
    rw [gVolume, hDegree, Complex.cpow_natCast]
    push_cast [C]
    rfl
  let q := stationGaussianGround_quarter n
  let f (a : PhaseSpace n) := weightG 1 a * (⟪x, A.W a x⟫_ℂ).re
  let g (a : PhaseSpace n) := Real.exp (-(2 * (1 + d) * temp 1) * ‖a‖ ^ 2)
  have hPacket := packet_int A x
  have hInnerInt : Integrable (fun a => ⟪x, packet A x a⟫_ℂ) :=
    (innerSL ℂ x).integrable_comp hPacket
  have hRealPacket (a : PhaseSpace n) : (⟪x, packet A x a⟫_ℂ).re = f a := by
    simp [packet, f, Complex.mul_re]
  have hFInt : Integrable f := by
    simpa only [Function.comp_apply, Complex.reCLM_apply, hRealPacket] using
      Complex.reCLM.integrable_comp hInnerInt
  have hQInt : Integrable (f ∘ q) := q.measurePreserving.integrable_comp_of_integrable hFInt
  have hGInt : Integrable g := gaussian_int (by positivity)
  have hMassQuarter : (∫ a, (f ∘ q) a) = ∫ a, f a :=
    q.measurePreserving.integral_comp q.toHomeomorph.measurableEmbedding f
  have hWeighted (a : PhaseSpace n) : 2 * g a ≤ f a + (f ∘ q) a := by
    have he : g a = weightG 1 a * Real.exp (-(1 + 2 * d) * temp 1 * ‖a‖ ^ 2) := by
      dsimp [g, weightG]
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = weightG 1 a * (2 * Real.exp (-(1 + 2 * d) * temp 1 * ‖a‖ ^ 2)) := by rw [he]; ring
      _ ≤ weightG 1 a * ((⟪x, A.W a x⟫_ℂ).re + (⟪x, A.W (quarter a) x⟫_ℂ).re) :=
        mul_le_mul_of_nonneg_left (hPair a) (weightG_pos _ _).le
      _ = _ := by
        change _ = f a + f (quarter a)
        simp only [f, mul_add, weightG, quarter_norm]
  have hIntegral : (∫ a, g a) ≤ ∫ a, f a := by
    have h := integral_mono (hGInt.const_mul 2) (hFInt.add hQInt) hWeighted
    change (∫ a, 2 * g a) ≤ ∫ a, f a + (f ∘ q) a at h
    rw [integral_const_mul, integral_add hFInt hQInt, hMassQuarter] at h
    linarith
  have hGauss : (∫ a, g a) = C * ((1 + d)⁻¹) ^ n := by
    unfold g
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
      stationGaussianGround_finrank]
    have he : (((2 * n : ℕ) : ℝ) / 2) = (n : ℝ) := by push_cast; ring
    rw [he, Real.rpow_natCast]
    dsimp only [C]
    rw [← mul_pow]
    have hDen : 0 < 1 + d := by positivity
    field_simp [hTemp.ne', hDen.ne']
  have hMass : (∫ a, f a) = (⟪x, A.average x⟫_ℂ).re := by
    change (∫ a, f a) = (⟪x, ∫ a, packet A x a⟫_ℂ).re
    rw [← integral_inner hPacket]
    change _ = Complex.reCLM (∫ a, ⟪x, packet A x a⟫_ℂ)
    rw [← Complex.reCLM.integral_comp_comm hInnerInt]
    simp only [Complex.reCLM_apply, hRealPacket]
  have hAvgNorm : ‖A.average x‖ ^ 2 = C * (⟪x, A.average x⟫_ℂ).re := by
    have hZero : weightG 1 (0 : PhaseSpace n) = 1 := by simp [weightG]
    have hFactor := factor A x x (0 : PhaseSpace n)
    rw [A.zero, hZero, Complex.ofReal_one, one_mul, hVolume] at hFactor
    have hSplit : (∫ a, (weightG 1 a : ℂ) * (C : ℂ) * ⟪x, A.W a x⟫_ℂ) =
        (C : ℂ) * ⟪x, A.average x⟫_ℂ := by
      change _ = (C : ℂ) * ⟪x, ∫ a, packet A x a⟫_ℂ
      rw [← integral_inner hPacket, ← integral_const_mul]
      apply integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
      rw [packet, inner_smul_right]
      ring
    rw [hSplit, inner_self_eq_norm_sq_to_K] at hFactor
    simpa only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using congrArg Complex.re hFactor
  let y : H.E := ((C⁻¹ : ℝ) : ℂ) • A.average x
  have hy : y ∈ A.ground :=
    A.ground.smul_mem _ (Submodule.le_topologicalClosure _ (LinearMap.mem_range_self A.average x))
  have hYNorm : ‖y‖ ^ 2 = C⁻¹ * (⟪x, A.average x⟫_ℂ).re := by
    change ‖((C⁻¹ : ℝ) : ℂ) • A.average x‖ ^ 2 = _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hC.le),
      mul_pow, hAvgNorm]
    field_simp [hC.ne']
  have hYInner : (⟪x, y⟫_ℂ).re = ‖y‖ ^ 2 := by
    rw [hYNorm]
    change (⟪x, ((C⁻¹ : ℝ) : ℂ) • A.average x⟫_ℂ).re = _
    rw [inner_smul_right]
    simp [Complex.mul_re]
  have hYLower : 1 - (n : ℝ) * d ≤ ‖y‖ ^ 2 := by
    rw [hYNorm, ← hMass]
    apply (stationGaussianGround_bernoulli hd n).trans
    rw [← div_eq_inv_mul, le_div_iff₀ hC, mul_comm, ← hGauss]
    exact hIntegral
  refine ⟨(⟨y, hy⟩ : A.ground), ?_⟩
  change ‖x - y‖ ^ 2 ≤ _
  rw [norm_sub_sq (𝕜 := ℂ), hx, RCLike.re_eq_complex_re, hYInner]
  linarith


end QG.Scalar.Measurements.Stations
