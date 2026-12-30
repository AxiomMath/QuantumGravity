import QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorL2
import QG.Scalar.Geometry.Dirichlet.Plancherel
import Mathlib.Analysis.Fourier.Convolution

/-! Identification of the Fourier commutator with the differentiated
product and its screened counterpart in the angular convention. -/

noncomputable section
open Filter MeasureTheory
open scoped Convolution ENNReal FourierTransform InnerProductSpace

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson.TensorTests

open private cartesianIntegral_bound from QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorL2
open private radial_screen_coordinate_norm_le_one from QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorSymbol

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

def radialAngularFactor : ℝ := (2 * Real.pi) ^ (-3 / 2 : ℝ)

def radialAngularInverse (f : Space3 → ℂ) (x : Space3) : ℂ :=
  (radialAngularFactor : ℂ) * 𝓕⁻ f ((2 * Real.pi)⁻¹ • x)

/-- The angular product spectrum uses the same Lebesgue convolution as the
commutator, with the angular normalization factor. -/
def radialAngularProductSpectrum (f g : Space3 → ℂ) : Space3 → ℂ :=
  (radialAngularFactor : ℂ) • (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g)

theorem radialAngularInverse_re (f : Space3 → ℂ) (x : Space3) :
    (radialAngularInverse f x).re = inverseReal f x := by
  have h : 0 < 2 * Real.pi := by positivity
  have he : 𝓕⁻ f ((2 * Real.pi)⁻¹ • x) = ∫ k, cis ⟪k,x⟫_ℝ * f k := by
    rw [Real.fourierInv_eq']
    refine integral_congr_ae (.of_forall fun k => ?_)
    change Complex.exp (↑(2 * Real.pi * ⟪k, (2 * Real.pi)⁻¹ • x⟫_ℝ) * Complex.I) • f k =
      cis ⟪k,x⟫_ℝ * f k
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]
    simp [cis, smul_eq_mul, mul_comm Complex.I]
  rw [radialAngularInverse, he]
  simp [inverseReal, radialAngularFactor]

theorem radialAngularInverse_product {f g : Space3 → ℂ}
    (hf : Integrable f) (hg : Integrable g) (x : Space3) :
    radialAngularInverse (radialAngularProductSpectrum f g) x =
      radialAngularInverse f x * radialAngularInverse g x := by
  have hConv : 𝓕⁻ (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g)
      ((2 * Real.pi)⁻¹ • x) =
      𝓕⁻ f ((2 * Real.pi)⁻¹ • x) * 𝓕⁻ g ((2 * Real.pi)⁻¹ • x) := by
    simp only [Real.fourierInv_eq_fourier_neg]
    exact Real.fourier_mul_convolution_eq hf hg _
  have hScale (v : Space3 → ℂ) (y : Space3) :
      𝓕⁻ ((radialAngularFactor : ℂ) • v) y = (radialAngularFactor : ℂ) * 𝓕⁻ v y := by
    simp only [Real.fourierInv_eq']
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun k => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  unfold radialAngularInverse radialAngularProductSpectrum
  rw [hScale, hConv]
  ring

private theorem cartesian_mul_integrable_ae {f g : Space3 → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hf₁ : Integrable f)
    (hg₂ : MemLp g 2 volume) :
    ∀ᵐ k ∂volume, Integrable (fun q => f q * g (k - q)) := by
  have hK : Measurable (fun p : Space3 × Space3 => f p.2 * g (p.1 - p.2)) :=
    (hf.comp measurable_snd).mul (hg.comp (measurable_fst.sub measurable_snd))
  have hF : eLpNorm (fun q => ‖f q‖ₑ) 1 volume < ∞ := by
    rw [eLpNorm_enorm _ hf.aestronglyMeasurable]
    exact (memLp_one_iff_integrable.mpr hf₁).eLpNorm_lt_top
  have hG : eLpNorm (fun q => ‖g q‖ₑ) 2 volume < ∞ := by
    rw [eLpNorm_enorm _ hg.aestronglyMeasurable]
    exact hg₂.eLpNorm_lt_top
  exact (cartesianIntegral_bound hf.enorm hg.enorm hF hG hK
    (fun k q => (enorm_mul (f q) (g (k - q))).le)).1

def screenedEntry (a b : Component) (u : Space3 → ℂ) (k : Space3) : ℂ :=
  screenCoordinate a k b * u k

private theorem screenedEntry_memLp {p : ℝ≥0∞} {u : Space3 → ℂ} (a b : Component)
    (hu : MemLp u p volume) : MemLp (screenedEntry a b u) p volume := by
  refine hu.mono ((measurable_screenCoordinate a b).aestronglyMeasurable.mul
    hu.aestronglyMeasurable) (.of_forall fun k => ?_)
  rw [screenedEntry, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (radial_screen_coordinate_norm_le_one k a b)

/-- The differentiated kernel equals the difference of the exact angular
product spectra with the screen on the output and on the input. In either
product the derivative is the multiplier `I * k_i` from `derivWeight`. -/
theorem radial_screen_commutator_inputDerivative_ae
    {d u : Space3 → ℂ} (hd : Measurable d) (hu : Measurable u)
    (hd₁ : Integrable d) (hdu : MemLp (derivWeight i u) 2 volume)
    (a b : Component) :
    (fun k => (radialAngularFactor : ℂ) *
      ∫ q, radialScreenCommutatorKernel false d u a b i k q) =ᵐ[volume]
      fun k => screenedEntry a b (radialAngularProductSpectrum d (derivWeight i u)) k -
        radialAngularProductSpectrum d (screenedEntry a b (derivWeight i u)) k := by
  let v := derivWeight i u
  have hv : Measurable v := by
    change Measurable (fun k : Space3 => (k i : ℂ) * Complex.I * u k)
    exact (((Complex.continuous_ofReal.measurable.comp
      (PiLp.continuous_apply 2 _ i).measurable)).mul measurable_const).mul hu
  have hs : Measurable (screenedEntry a b v) := (measurable_screenCoordinate a b).mul hv
  filter_upwards [cartesian_mul_integrable_ae hd hv hd₁ hdu,
    cartesian_mul_integrable_ae hd hs hd₁ (screenedEntry_memLp a b hdu)] with k h₁ h₂
  change (radialAngularFactor : ℂ) * (∫ q, radialScreenCommutatorKernel false d u a b i k q) =
    screenCoordinate a k b * ((radialAngularFactor : ℂ) * ∫ q, d q * v (k - q)) -
      (radialAngularFactor : ℂ) * ∫ q, d q * screenedEntry a b v (k - q)
  have he : (∫ q, radialScreenCommutatorKernel false d u a b i k q) =
      ∫ q, screenCoordinate a k b * (d q * v (k - q)) -
        d q * screenedEntry a b v (k - q) := by
    refine integral_congr_ae (.of_forall fun q => ?_)
    simp only [radialScreenCommutatorKernel, Bool.false_eq_true, ite_false, screenedEntry, v, derivWeight]
    ring
  rw [he, integral_sub (h₁.const_mul _) h₂, integral_const_mul]
  ring

/-- The factor `I * k_i` is exactly the Cartesian spatial derivative
of the angular inverse on spectra with an integrable first moment. -/
theorem radialAngularInverse_derivWeight {f : Space3 → ℂ} (hf : Integrable f)
    (hMoment : Integrable (fun k : Space3 => ‖k‖ * ‖f k‖)) (i : Axis) (x : Space3) :
    fderiv ℝ (radialAngularInverse f) x (axis i) =
      radialAngularInverse (derivWeight i f) x := by
  let s := 2 * Real.pi
  let T : Space3 →L[ℝ] Space3 := (-s⁻¹) • ContinuousLinearMap.id ℝ Space3
  let g := VectorFourier.fourierSMulRight (innerSL ℝ) f
  have hT (r : Space3) : T r = -(s⁻¹ • r) := by simp [T]
  have hForm (v : Space3 → ℂ) : radialAngularInverse v =
      fun r => (radialAngularFactor : ℂ) * 𝓕 v (T r) := by
    funext r
    rw [radialAngularInverse, Real.fourierInv_eq_fourier_neg, hT]
  have hD := ((Real.hasFDerivAt_fourier hf hMoment (T x)).comp x T.hasFDerivAt).const_mul
    (radialAngularFactor : ℂ)
  have hg : Integrable g := by
    refine (hMoment.const_mul (2 * Real.pi * ‖(innerSL ℝ :
      Space3 →L[ℝ] Space3 →L[ℝ] ℝ)‖)).mono' hf.aestronglyMeasurable.fourierSMulRight ?_
    exact .of_forall fun k => by
      simpa only [mul_assoc] using VectorFourier.norm_fourierSMulRight_le (innerSL ℝ) f k
  have hSpec (k : Space3) : g k (T (axis i)) = derivWeight i f k := by
    rw [show g = VectorFourier.fourierSMulRight (innerSL ℝ) f from rfl,
      VectorFourier.fourierSMulRight_apply, hT]
    change -(2 * Real.pi * Complex.I) • ⟪k, -(s⁻¹ • axis i)⟫_ℝ • f k = _
    rw [inner_neg_right, real_inner_smul_right]
    have hAxis : ⟪k, axis i⟫_ℝ = k i := by simp [axis, EuclideanSpace.inner_single_right]
    rw [hAxis]
    have hs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [s]; positivity)
    have hs' : (2 : ℂ) * (Real.pi : ℂ) = (s : ℂ) := by push_cast [s]; rfl
    simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_inv, hs', derivWeight]
    field_simp
  rw [hForm f, hForm (derivWeight i f)]
  change (fderiv ℝ (fun r => (radialAngularFactor : ℂ) * (𝓕 f ∘ ⇑T) r) x) (axis i) = _
  rw [hD.fderiv]
  change (radialAngularFactor : ℂ) * 𝓕 g (T x) (T (axis i)) = _
  rw [Real.fourier_continuousLinearMap_apply hg, funext hSpec]

/-- The differentiated angular convolution produces an ordinary physical
product. The statement keeps the complex inverse before taking the real
part, so it also applies to individual complex screen entries. -/
theorem radial_angular_derivative_product {d u : Space3 → ℂ} (i : Axis)
    (hd : Integrable d) (hu : Integrable (derivWeight i u)) (x : Space3) :
    radialAngularInverse (radialAngularProductSpectrum d (derivWeight i u)) x =
      radialAngularInverse d x * radialAngularInverse (derivWeight i u) x :=
  radialAngularInverse_product hd hu x

end QG.Scalar.Geometry
