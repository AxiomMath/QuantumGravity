import QG.Scalar.Geometry.Dirichlet.EllipticTestPairing
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.Distribution.FourierMultiplier

/-! Fourier inversion of the real Schwartz operator 1 − Δ + Δ². -/

noncomputable section
open Filter Function Set SchwartzMap FourierTransform LineDeriv Laplacian
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry

private abbrev ComplexTest := 𝓢(Space3, ℂ)

private theorem hasTemperateGrowth_inv_of_one_le {g : Space3 → ℝ}
    (hg : HasTemperateGrowth g) (hg₁ : ∀ x, 1 ≤ g x) :
    HasTemperateGrowth (fun x => (g x)⁻¹) := by
  let U : Set ℝ := Ioi (1 / 2)
  have hU : IsOpen U := isOpen_Ioi
  have hrange : range g ⊆ U := by
    rintro _ ⟨x, rfl⟩
    exact lt_of_lt_of_le (by norm_num) (hg₁ x)
  have hsmooth : ContDiffOn ℝ ∞ (fun x : ℝ => 1 / x) U := by
    apply contDiffOn_const.div contDiffOn_id
    intro x hx
    exact (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hx).ne'
  suffices HasTemperateGrowth ((fun x : ℝ => 1 / x) ∘ g) by simpa [one_div, Function.comp_def] using this
  apply HasTemperateGrowth.comp' hrange hU.uniqueDiffOn hsmooth _ hg
  intro N
  let C (n : ℕ) := (n.factorial : ℝ) * 2 ^ (n + 1)
  refine ⟨0, ∑ n ∈ Finset.range (N + 1), C n, by positivity, ?_⟩
  intro n hn x hx
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_one_div n hU hx, pow_zero, mul_one]
  have hx₀ : 0 < x := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hx
  have hxInv : x⁻¹ ≤ 2 := by
    change (1 / 2 : ℝ) < x at hx
    exact (inv_le_comm₀ hx₀ (by norm_num)).2 (by simpa [one_div] using hx.le)
  have hz : (-1 : ℤ) - ↑n = -(↑(n + 1 : ℕ) : ℤ) := by omega
  simp only [hz]
  change ‖(-1 : ℝ) ^ n * (n.factorial : ℝ) * x ^ (-(↑(n + 1 : ℕ) : ℤ))‖ ≤ _
  rw [zpow_neg, zpow_natCast, ← inv_pow, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, Real.norm_natCast, norm_pow, Real.norm_of_nonneg (inv_nonneg.mpr hx₀.le)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hx₀.le) hxInv _) (by positivity)).trans
    (Finset.single_le_sum (f := C) (fun _ _ => by positivity) (Finset.mem_range_succ_iff.mpr hn))

private def lapFrequency (ξ : Space3) : ℝ := (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2

private def ellipticFrequency (ξ : Space3) : ℝ :=
  1 + lapFrequency ξ + lapFrequency ξ ^ 2

private theorem ellipticFrequency_lower (ξ : Space3) : 1 ≤ ellipticFrequency ξ :=
  le_add_of_nonneg_right (by unfold lapFrequency; positivity) |>.trans
    (le_add_of_nonneg_right (sq_nonneg (lapFrequency ξ)))

private theorem ellipticFrequency_growth : HasTemperateGrowth ellipticFrequency := by
  have h : HasTemperateGrowth lapFrequency :=
    (HasTemperateGrowth.const ((2 * Real.pi) ^ 2)).mul (hasTemperateGrowth_norm_sq Space3)
  exact ((HasTemperateGrowth.const 1).add h).add (h.pow 2)

private def ellipticComplex (g : ComplexTest) : ComplexTest := g - Δ g + Δ (Δ g)

private theorem fourier_lap (g : ComplexTest) (ξ : Space3) :
    𝓕 (Δ g) ξ = -(lapFrequency ξ : ℂ) * 𝓕 g ξ := by
  rw [laplacian_eq_fourierMultiplierCLM, FourierTransform.fourier_smul,
    fourierMultiplierCLM_apply, fourier_fourierInv_eq]
  simp only [smul_apply, smulLeftCLM_apply_apply (hasTemperateGrowth_norm_sq Space3),
    Complex.real_smul, lapFrequency, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

private theorem ellipticComplex_fourier (g : ComplexTest) (ξ : Space3) :
    𝓕 (ellipticComplex g) ξ = (ellipticFrequency ξ : ℂ) * 𝓕 g ξ := by
  have fourier_sub (u v : ComplexTest) : 𝓕 (u - v) = 𝓕 u - 𝓕 v :=
    map_sub (fourierEquiv ℂ ComplexTest) u v
  simp only [ellipticComplex, FourierTransform.fourier_add, fourier_sub,
    _root_.add_apply, _root_.sub_apply, fourier_lap, ellipticFrequency,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]
  ring

private def solveComplex (f : ComplexTest) : ComplexTest :=
  fourierMultiplierCLM ℂ (fun ξ => (ellipticFrequency ξ)⁻¹) f

private theorem solveComplex_right (f : ComplexTest) : ellipticComplex (solveComplex f) = f := by
  apply (fourierEquiv ℂ ComplexTest).injective
  change 𝓕 (ellipticComplex (solveComplex f)) = 𝓕 f
  ext ξ
  rw [ellipticComplex_fourier, solveComplex, fourierMultiplierCLM_apply, fourier_fourierInv_eq,
    smulLeftCLM_apply_apply (hasTemperateGrowth_inv_of_one_le ellipticFrequency_growth
      ellipticFrequency_lower), Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (ellipticFrequency_lower ξ)).ne'),
    one_mul]

private theorem ellipticComplex_injective : Injective ellipticComplex := by
  intro f g h
  apply (fourierEquiv ℂ ComplexTest).injective
  change 𝓕 f = 𝓕 g
  ext ξ
  have he := congrArg (fun u : ComplexTest => 𝓕 u ξ) h
  rw [ellipticComplex_fourier, ellipticComplex_fourier] at he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (ellipticFrequency_lower ξ)).ne') he

private def realPart : ComplexTest →L[ℝ] Test :=
  SchwartzMap.postcompCLM Complex.reCLM

private theorem realPart_lineDeriv (v : Space3) (u : ComplexTest) :
    realPart (lineDerivOp v u) = lineDerivOp v (realPart u) := by
  ext x
  simp only [realPart, postcompCLM_apply, lineDerivOp_apply_eq_fderiv]
  change Complex.reCLM (fderiv ℝ (⇑u) x v) = fderiv ℝ (Complex.reCLM ∘ u) x v
  rw [fderiv_comp x Complex.reCLM.differentiableAt (u.differentiable x), ContinuousLinearMap.fderiv]
  rfl

private theorem realPart_laplacian (u : ComplexTest) :
    realPart (Δ u) = Δ (realPart u) := by
  simp only [laplacian_eq_sum (EuclideanSpace.basisFun Axis ℝ), map_sum, realPart_lineDeriv]

private theorem laplacian_testLap (g : Test) : Δ g = testLap g := by
  rw [laplacian_eq_sum (EuclideanSpace.basisFun Axis ℝ)]
  simp only [EuclideanSpace.basisFun_apply, testLap, sum_apply, ContinuousLinearMap.comp_apply]
  rfl

private theorem complexTest_lineDeriv (v : Space3) (f : Test) :
    complexTest (lineDerivOp v f) = lineDerivOp v (complexTest f) := by
  ext x
  simp only [complexTest, postcompCLM_apply, lineDerivOp_apply_eq_fderiv]
  change Complex.ofRealCLM (fderiv ℝ (⇑f) x v) = fderiv ℝ (Complex.ofRealCLM ∘ f) x v
  rw [fderiv_comp x Complex.ofRealCLM.differentiableAt (f.differentiable x), ContinuousLinearMap.fderiv]
  rfl

private theorem complexTest_laplacian (f : Test) :
    complexTest (Δ f) = Δ (complexTest f) := by
  simp only [laplacian_eq_sum (EuclideanSpace.basisFun Axis ℝ), map_sum, complexTest_lineDeriv]

private theorem ellipticComplex_realPart (u : ComplexTest) :
    realPart (ellipticComplex u) = ellipticTest (realPart u) := by
  simp only [ellipticComplex, ellipticTest, map_add, map_sub, realPart_laplacian, laplacian_testLap]

private theorem ellipticComplex_complexTest (f : Test) :
    complexTest (ellipticTest f) = ellipticComplex (complexTest f) := by
  simp only [ellipticComplex, ellipticTest, map_add, map_sub, ← laplacian_testLap, complexTest_laplacian]

private theorem realPart_complexTest (f : Test) : realPart (complexTest f) = f := by
  ext x
  simp [realPart, complexTest_apply]

/-- 1 − Δ + Δ² maps the real Schwartz test space onto itself. -/
theorem ellipticTest_surjective : Surjective ellipticTest := by
  intro f
  refine ⟨realPart (solveComplex (complexTest f)), ?_⟩
  rw [← ellipticComplex_realPart, solveComplex_right, realPart_complexTest]

/-- The real Schwartz solution to (1 − Δ + Δ²) g = f is unique. -/
theorem ellipticTest_injective : Injective ellipticTest := by
  intro f g h
  have he := congrArg complexTest h
  rw [ellipticComplex_complexTest, ellipticComplex_complexTest] at he
  simpa only [realPart_complexTest] using congrArg realPart (ellipticComplex_injective he)

theorem ellipticTest_bijective : Bijective ellipticTest :=
  ⟨ellipticTest_injective, ellipticTest_surjective⟩

end QG.Scalar.Geometry.Dirichlet
