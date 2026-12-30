import QG.Boson.Labels
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A compact Cartesian cutoff gives Fourier dual tests in the original
radian-momentum normalization. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate FourierTransform InnerProductSpace SchwartzMap

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Boson.Labels

open private frequencyScale frequencyScale_pos fourierFactor scaleFrequency complexify
  transformSchwartz_formula fourierFactor_jacobian inner_schwartz from QG.Boson.Labels.Fourier

private abbrev ComplexTest := 𝓢(Space3, ℂ)

/-- Extend the real Schwartz transform to the complex cutoff tests. -/
def faceFlatComplexFourier (f : ComplexTest) : ComplexTest :=
  fourierFactor •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ scaleFrequency (𝓕 f)

private theorem faceFlatComplexFourier_apply (f : ComplexTest) (k : Space3) :
    faceFlatComplexFourier f k =
      (fourierFactor : ℂ) * ∫ x, Complex.exp (-Complex.I * ⟪k,x⟫_ℝ) * f x := by
  change (fourierFactor : ℂ) * (𝓕 f) (frequencyScale⁻¹ • k) = _
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  congr 1
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, inner_smul_right, smul_eq_mul]
  congr 2
  rw [real_inner_comm x k]
  have hc : (frequencyScale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr frequencyScale_pos.ne'
  push_cast
  push_cast [frequencyScale] at hc ⊢
  field_simp [hc]

private theorem faceFlatComplexFourier_parseval (f g : ComplexTest) :
    (∫ k, conj (faceFlatComplexFourier f k) * faceFlatComplexFourier g k) =
      ∫ x, conj (f x) * g x := by
  let G : Space3 → ℂ := fun k => conj ((𝓕 f) k) * (𝓕 g) k
  have hterm (k : Space3) : conj (faceFlatComplexFourier f k) * faceFlatComplexFourier g k =
      (fourierFactor ^ 2 : ℝ) * G (frequencyScale⁻¹ • k) := by
    change conj ((fourierFactor : ℂ) * (𝓕 f) (frequencyScale⁻¹ • k)) *
      ((fourierFactor : ℂ) * (𝓕 g) (frequencyScale⁻¹ • k)) = _
    simp only [map_mul, Complex.conj_ofReal, G]
    push_cast
    ring
  simp_rw [hterm]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ _
    (hR := inv_nonneg.mpr frequencyScale_pos.le)]
  simp only [finrank_euclideanSpace_fin, inv_pow, inv_inv, Complex.real_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul, fourierFactor_jacobian, Complex.ofReal_one, one_mul,
    ← inner_schwartz (𝓕 f) (𝓕 g), ← SchwartzMap.toLp_fourier_eq, ← SchwartzMap.toLp_fourier_eq,
    Lp.inner_fourier_eq, inner_schwartz]

/-- The smooth physical cutoff is a real bump before complexification. -/
def faceFlatBumpSchwartz (χ : ContDiffBump (0 : Space3)) : ComplexTest :=
  (χ.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp χ.contDiff)

/-- Modulate the spatial bump by the original radian-momentum plane wave. -/
def faceFlatBumpModulation (χ : ContDiffBump (0 : Space3)) (k : Space3) : ComplexTest :=
  ((χ.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)).mul_left).toSchwartzMap
    (((contDiff_const (c := Complex.I) |>.mul (Complex.ofRealCLM.contDiff.comp
      ((innerSL ℝ) k).contDiff)).cexp).mul (Complex.ofRealCLM.contDiff.comp χ.contDiff))

theorem faceFlatBumpModulation_fourier (χ : ContDiffBump (0 : Space3)) (k l : Space3) :
    faceFlatComplexFourier (faceFlatBumpModulation χ k) l =
      faceFlatComplexFourier (faceFlatBumpSchwartz χ) (l-k) := by
  rw [faceFlatComplexFourier_apply, faceFlatComplexFourier_apply]
  congr 1
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  change Complex.exp (-Complex.I * ⟪l,x⟫_ℝ) *
      (Complex.exp (Complex.I * ⟪k,x⟫_ℝ) * (χ x : ℂ)) =
    Complex.exp (-Complex.I * ⟪l-k,x⟫_ℝ) * (χ x : ℂ)
  rw [← mul_assoc, ← Complex.exp_add, inner_sub_left]
  congr 2
  push_cast
  ring

/-- Evaluate the Fourier coefficient by duality with the translated Fourier transform of a
single physical cutoff. -/
theorem faceFlatFourier_dual (χ : ContDiffBump (0 : Space3)) (f : Test)
    (hs : tsupport f ⊆ Metric.closedBall 0 χ.rIn) (k : Space3) :
    transformSchwartz f k = (fourierFactor : ℂ) *
      ∫ l, conj (faceFlatComplexFourier (faceFlatBumpSchwartz χ) (l-k)) *
        transformSchwartz f l := by
  have hF : faceFlatComplexFourier (complexify f) = transformSchwartz f := by
    ext1 x
    rw [transformSchwartz_formula]
    rfl
  simp_rw [← faceFlatBumpModulation_fourier χ k, ← hF]
  rw [faceFlatComplexFourier_parseval, faceFlatComplexFourier_apply]
  congr 1
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  change Complex.exp (-Complex.I * ⟪k,x⟫_ℝ) * (f x : ℂ) =
    conj (Complex.exp (Complex.I * ⟪k,x⟫_ℝ) * (χ x : ℂ)) * (f x : ℂ)
  by_cases hx : x ∈ tsupport f
  · rw [χ.one_of_mem_closedBall (hs hx), Complex.ofReal_one, mul_one,
      ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  · rw [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, mul_zero, mul_zero]

end QG.Scalar.Laboratory
