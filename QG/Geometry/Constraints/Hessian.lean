import QG.Geometry.Constraints.HardyL4
import QG.Geometry.Constraints.RieszAverage

/-! The L⁴ estimate for the Hessian. The paired Fourier identity uses
the test (∂ᵢ∂ⱼ f)³, so only integrable Fourier data enter the averaging
argument. No inverse Laplacian on an ambient completion is assumed. -/

noncomputable section
open MeasureTheory SchwartzMap FourierTransform LineDeriv
open scoped ENNReal FourierTransform InnerProductSpace
namespace QG.Geometry
open ScalarModel

def testLap : Test →L[ℝ] Test := ∑ i, testD i ∘L testD i

theorem testLap_apply (f : Test) : ⇑(testLap f) = grad2 f := by
  funext x
  simp only [testLap, sum_apply, ContinuousLinearMap.comp_apply, testD_apply, grad2]

def complexTest : Test →L[ℝ] SchwartzMap Space3 ℂ := postcompCLM Complex.ofRealCLM

theorem complexTest_apply (f : Test) (x : Space3) : complexTest f x = (f x : ℂ) := rfl

theorem complexTest_norm (f : Test) :
    eLpNorm (complexTest f) 4 volume = eLpNorm f 4 volume :=
  eLpNorm_congr_norm_ae (complexTest f).continuous.aestronglyMeasurable
    f.continuous.aestronglyMeasurable (.of_forall fun _ => Complex.norm_real _)

theorem fourier_testD (i : Axis) (f : Test) (ξ : Space3) :
    𝓕 (complexTest (testD i f)) ξ =
      (2 * Real.pi * Complex.I) * ((ξ i : ℂ) * 𝓕 (complexTest f) ξ) := by
  have he : complexTest (testD i f) = lineDerivOp (axis i) (complexTest f) := by
    ext x
    rw [lineDerivOp_apply_eq_fderiv]
    change Complex.ofRealCLM (fderiv ℝ f x (axis i)) =
      (fderiv ℝ (Complex.ofRealCLM ∘ f) x) (axis i)
    rw [fderiv_comp x Complex.ofRealCLM.differentiableAt (f.differentiable _),
      ContinuousLinearMap.fderiv]
    rfl
  have ht : Function.HasTemperateGrowth (fun x : Space3 => ⟪x, axis i⟫_ℝ) :=
    ((innerSL ℝ).flip (axis i)).hasTemperateGrowth
  rw [he, fourier_lineDerivOp_eq, smul_apply, smulLeftCLM_apply_apply ht,
    smul_eq_mul, Complex.real_smul]
  simp [axis, EuclideanSpace.inner_single_right]

theorem fourier_testLap (f : Test) (ξ : Space3) :
    𝓕 (complexTest (testLap f)) ξ =
      (2 * Real.pi * Complex.I)^2 * (‖ξ‖ ^ 2 : ℝ) * 𝓕 (complexTest f) ξ := by
  change fourierTransformCLM ℂ (complexTest (testLap f)) ξ = _
  simp only [testLap, sum_apply, ContinuousLinearMap.comp_apply, map_sum,
    fourierTransformCLM_apply, fourier_testD, EuclideanSpace.real_norm_sq_eq,
    Complex.ofReal_sum, Complex.ofReal_pow, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem hessian_multiplier (i j : Axis) (f : Test) (ξ : Space3) :
    𝓕 (complexTest (testD i (testD j f))) ξ =
      directionMultiplier i ξ * (directionMultiplier j ξ * 𝓕 (complexTest (testLap f)) ξ) := by
  rw [fourier_testD, fourier_testD, fourier_testLap]
  by_cases hξ : ξ = 0
  · simp [hξ]
  have h : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
  simp only [directionMultiplier, Complex.ofReal_div, Complex.ofReal_pow]
  field_simp

theorem quartic_integral (f : Test) :
    (eLpNorm f 4 volume).toReal ^ 4 = ∫ x, f x ^ 4 := by
  rw [l4_eq, ← Real.rpow_mul_natCast (integral_nonneg (fun x => by positivity))]
  norm_num

theorem pair_cube_bound (f : Test) {G : Space3 → ℂ} (hG : MemLp G 4 volume) :
    ‖∫ x, complexTest (testCube f) x * G x‖ ≤
      (eLpNorm f 4 volume).toReal ^ 3 * (eLpNorm G 4 volume).toReal := by
  have hp : (4 / 3 : ℝ).HolderConjugate 4 := by rw [Real.holderConjugate_iff]; norm_num
  have hm : MemLp G (ENNReal.ofReal 4) volume := by simpa using hG
  have h := integral_mul_norm_le_Lp_mul_Lq hp ((complexTest (testCube f)).memLp _ _) hm
  have hpow (x : Space3) : ‖complexTest (testCube f) x‖ ^ (4 / 3 : ℝ) = f x ^ 4 := by
    rw [complexTest_apply, Complex.norm_real, testCube_apply, norm_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _), show ((3 : ℕ) : ℝ) * (4 / 3) = 4 by norm_num,
      norm_rpow_four]
  simp_rw [hpow] at h
  rw [l4_eq, ← Real.rpow_mul_natCast (integral_nonneg (fun x => by positivity)),
    show (1 / 4 : ℝ) * ((3 : ℕ) : ℝ) = 1 / (4 / 3) by norm_num, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hG.aestronglyMeasurable,
    show (4 : ℝ≥0∞).toReal = (4 : ℝ) by norm_num, ← one_div]
  exact (norm_integral_le_integral_norm _).trans (by simpa only [norm_mul] using h)

theorem signProduct_integrable {g : Space3 → ℂ} (v : Space3) (hg : Integrable g) :
    Integrable (signProduct v g) :=
  memLp_one_iff_integrable.mp (memLp_signProduct v (memLp_one_iff_integrable.mpr hg))

theorem sign_pair_bound (f : Test) {g : Space3 → ℂ} (hg : Integrable g) (h₂ : MemLp g 2 volume)
    (v w : Space3) :
    ‖∫ ξ, freqSign w ξ * (freqSign v ξ * (𝓕⁻ (complexTest (testCube f)) ξ * g ξ))‖ ≤
      (eLpNorm f 4 volume).toReal ^ 3 * (9 * (eLpNorm (𝓕⁻ g) 4 volume).toReal) := by
  have hv := fourierInv_freqSign_bound v hg h₂
  have hw := fourierInv_freqSign_bound w (signProduct_integrable v hg) (memLp_signProduct v h₂)
  let u := signProduct w (signProduct v g)
  have hu : Integrable u := signProduct_integrable w (signProduct_integrable v hg)
  have hle : eLpNorm (𝓕⁻ u) 4 volume ≤ 9 * eLpNorm (𝓕⁻ g) 4 volume := by
    apply hw.2.2.trans
    rw [show (9 : ℝ≥0∞) = 3 * 3 by norm_num, mul_assoc]
    exact mul_le_mul_of_nonneg_left hv.2.2 (by positivity)
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_lt_top (by norm_num : (9 : ℝ≥0∞) < ∞) hv.1.eLpNorm_lt_top).ne hle
  rw [ENNReal.toReal_mul, show (9 : ℝ≥0∞).toReal = 9 by norm_num] at hreal
  have he (ξ : Space3) :
      freqSign w ξ * (freqSign v ξ * (𝓕⁻ (complexTest (testCube f)) ξ * g ξ)) =
        𝓕⁻ (complexTest (testCube f)) ξ * u ξ := by unfold u signProduct; ring
  simp_rw [he]
  rw [← integral_fourierInv_pair hu]
  exact (pair_cube_bound f hw.2.1).trans (mul_le_mul_of_nonneg_left hreal (by positivity))

theorem hessian_L4 :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Test) (i j : Axis),
      (eLpNorm (testD i (testD j f)) 4 volume).toReal ≤
        C * (eLpNorm (testLap f) 4 volume).toReal := by
  obtain ⟨K, hK, h⟩ := average_hessian
  refine ⟨9*K, by positivity, fun f i j => ?_⟩
  let u := testD i (testD j f)
  let g := 𝓕 (complexTest (testLap f))
  let φ := complexTest (testCube u)
  have hi : Integrable (fun ξ => (𝓕⁻ φ) ξ * g ξ) :=
    g.integrable.bdd_mul (𝓕⁻ φ).continuous.aestronglyMeasurable
      (.of_forall (𝓕⁻ φ).toBoundedContinuousFunction.norm_coe_le_norm)
  have hs := h i j _ hi _ (by positivity) (sign_pair_bound u g.integrable (g.memLp 2 _))
  have ginv : 𝓕⁻ (⇑g) = ⇑(complexTest (testLap f)) := by
    unfold g
    rw [← fourierInv_coe, fourierInv_fourier_eq]
  have he (ξ : Space3) : directionMultiplier i ξ *
      (directionMultiplier j ξ * (𝓕⁻ φ ξ * g ξ)) = 𝓕⁻ φ ξ * 𝓕 (complexTest u) ξ := by
    unfold u g
    rw [hessian_multiplier]
    ring
  have hu : 𝓕⁻ (⇑(𝓕 (complexTest u) : SchwartzMap Space3 ℂ)) = ⇑(complexTest u) := by
    rw [← fourierInv_coe, fourierInv_fourier_eq]
  simp_rw [he, ← integral_fourierInv_pair (𝓕 (complexTest u)).integrable, hu, ginv,
    complexTest_norm] at hs
  have hpow (x : Space3) : φ x * complexTest u x = ((u x ^ 4 : ℝ) : ℂ) := by
    simp [φ, complexTest_apply, testCube_apply, pow_succ]
  simp_rw [hpow, integral_complex_ofReal, ← quartic_integral, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (eLpNorm u 4 volume).toReal ^ 4)] at hs
  change (eLpNorm u 4 volume).toReal ≤ _
  by_cases hzero : (eLpNorm u 4 volume).toReal = 0
  · rw [hzero]
    positivity
  have hpos := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hzero)
  apply (mul_le_mul_iff_right₀ (pow_pos hpos 3)).mp
  nlinarith only [hs]

end QG.Geometry
