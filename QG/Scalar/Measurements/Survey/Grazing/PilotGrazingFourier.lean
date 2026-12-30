import QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSchwartzFourier
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingGaussianEquation

/-! Fourier inversion and quantization of coordinate words in the radian convention. -/

noncomputable section

open MeasureTheory
open scoped FourierTransform InnerProductSpace LineDeriv SchwartzMap

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission

open private frequencyScale frequencyScale_pos fourierFactor fourierFactor_jacobian
  from QG.Boson.Labels.Fourier
open private faceFlatComplexFourier_apply from QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality
open private grazingComplexFourier_apply from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSchwartzFourier

set_option autoImplicit false

/-- A second face-flat transform, evaluated at the reflected point, inverts the first. -/
theorem pilotGrazingFourier_inversion (f : 𝓢(Space3, ℂ)) (x : Space3) :
    faceFlatComplexFourier (faceFlatComplexFourier f) (-x) = f x := by
  let G : Space3 → ℂ := fun p =>
    Complex.exp (Complex.I * (frequencyScale * ⟪p, x⟫_ℝ : ℝ)) * (𝓕 f) p
  have hterm (k : Space3) :
      Complex.exp (-Complex.I * ⟪-x, k⟫_ℝ) * faceFlatComplexFourier f k =
        (fourierFactor : ℂ) * G (frequencyScale⁻¹ • k) := by
    change Complex.exp (-Complex.I * ⟪-x, k⟫_ℝ) *
        ((fourierFactor : ℂ) * (𝓕 f) (frequencyScale⁻¹ • k)) =
      (fourierFactor : ℂ) *
        (Complex.exp (Complex.I * (frequencyScale * ⟪frequencyScale⁻¹ • k, x⟫_ℝ : ℝ)) *
          (𝓕 f) (frequencyScale⁻¹ • k))
    rw [inner_neg_left, real_inner_smul_left, ← mul_assoc frequencyScale,
      mul_inv_cancel₀ frequencyScale_pos.ne', one_mul, real_inner_comm x k,
      Complex.ofReal_neg, mul_neg, neg_mul, neg_neg, mul_left_comm]
  have hInv : (∫ k, G k) = f x := by
    calc
      _ = (𝓕⁻ (𝓕 f)) x := by
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
        apply integral_congr_ae (ae_of_all _ fun k => ?_)
        simp only [G, frequencyScale, smul_eq_mul, mul_comm Complex.I]
      _ = _ := by rw [FourierTransform.fourierInv_fourier_eq]
  have hIntegrand :
      (∫ k : Space3, Complex.exp (-Complex.I * ⟪-x, k⟫_ℝ) * faceFlatComplexFourier f k) =
        ∫ k : Space3, (fourierFactor : ℂ) * G (frequencyScale⁻¹ • k) :=
    integral_congr_ae (ae_of_all _ hterm)
  rw [faceFlatComplexFourier_apply (faceFlatComplexFourier f) (-x), hIntegrand, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume G frequencyScale_pos.le,
    finrank_euclideanSpace_fin, hInv, Complex.real_smul]
  have hJac : (fourierFactor : ℂ) ^ 2 * (frequencyScale : ℂ) ^ 3 = 1 := by
    exact_mod_cast fourierFactor_jacobian
  calc
    _ = ((fourierFactor : ℂ) ^ 2 * (frequencyScale : ℂ) ^ 3) * f x := by push_cast; ring
    _ = _ := by rw [hJac, one_mul]

private theorem faceFlatComplexFourier_eq_grazing (f : 𝓢(Space3, ℂ)) :
    faceFlatComplexFourier f = grazingComplexFourier f := by
  apply SchwartzMap.ext
  intro k
  rw [grazingComplexFourier_apply]
  rfl

private def grazingFourierMomentum (i : Fin 3) (f : 𝓢(Space3, ℂ)) : 𝓢(Space3, ℂ) :=
  (-Complex.I) • grazingSchwartzD i f

private theorem grazingFourierMomentum_transform (i : Fin 3) (f : 𝓢(Space3, ℂ)) :
    grazingComplexFourier (grazingFourierMomentum i f) =
      grazingSchwartzX i (grazingComplexFourier f) := by
  rw [grazingFourierMomentum, map_smul, grazingComplexFourier_D, smul_smul,
    neg_mul, Complex.I_mul_I, neg_neg, one_smul]

private theorem grazingFourierMomentum_apply (i : Fin 3) (f : 𝓢(Space3, ℂ))
    (a : (Fin 3 → ℝ) → ℂ) (hf : ∀ X : Space3, f X = a (fun j => X j)) (X : Space3) :
    grazingFourierMomentum i f X = pilotGrazingMomentum i a (fun j => X j) := by
  have hpath : (fun t : ℝ => f (X + t • axis i)) =
      fun t => a ((fun j => X j) + t • Pi.single i 1) := by
    funext t
    exact hf (X + t • axis i)
  simp only [grazingFourierMomentum, smul_apply, smul_eq_mul, grazingSchwartzD,
    SchwartzMap.lineDerivOp_apply, lineDeriv, pilotGrazingMomentum, hpath]

private def grazingFourierPolynomial (v : List (Fin 3)) (z : Space3) : ℂ :=
  (v.map (fun j => (z j : ℂ))).prod

private theorem grazingFourierPolynomial_growth (v : List (Fin 3)) :
    (grazingFourierPolynomial v).HasTemperateGrowth := by
  induction v with
  | nil => exact Function.HasTemperateGrowth.const 1
  | cons i v ih =>
    have hi : (fun z : Space3 => (z i : ℂ)).HasTemperateGrowth :=
      (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasTemperateGrowth
    exact hi.fun_mul ih

private theorem grazingFourierPolynomial_transform (v : List (Fin 3))
    (f : 𝓢(Space3, ℂ)) (z : Space3) :
    grazingComplexFourier (v.foldr grazingFourierMomentum f) z =
      grazingFourierPolynomial v z * grazingComplexFourier f z := by
  induction v with
  | nil => simp [grazingFourierPolynomial]
  | cons i v ih =>
    rw [List.foldr_cons, grazingFourierMomentum_transform, grazingSchwartzX_apply, ih]
    simp only [grazingFourierPolynomial, grazingCoordinate, List.map_cons, List.prod_cons, mul_assoc]

private theorem grazingFourierWord_apply (v : List (Fin 3)) (f : 𝓢(Space3, ℂ))
    (a : (Fin 3 → ℝ) → ℂ) (hf : ∀ X : Space3, f X = a (fun j => X j)) :
    ∀ X : Space3, v.foldr grazingFourierMomentum f X =
      v.foldr pilotGrazingMomentum a (fun j => X j) := by
  induction v with
  | nil => exact hf
  | cons i v ih => exact grazingFourierMomentum_apply i _ _ ih

/-- A frequency monomial quantizes to the ordered word of Cartesian momenta. -/
theorem pilotGrazingFourier_word (g : 𝓢(Space3, ℂ)) (a : (Fin 3 → ℝ) → ℂ)
    (hg : ∀ x : Space3, g x = a (fun i => x i)) (v : List (Fin 3)) :
    let R := fun z : Space3 => (v.map (fun j => (z j:ℂ))).prod
    Function.HasTemperateGrowth R ∧ ∀ X : Space3, faceFlatComplexFourier
      (SchwartzMap.smulLeftCLM ℂ R (faceFlatComplexFourier g)) (-X) =
        v.foldr pilotGrazingMomentum a (fun i => X i) := by
  have hR := grazingFourierPolynomial_growth v
  have hTransform : faceFlatComplexFourier (v.foldr grazingFourierMomentum g) =
      SchwartzMap.smulLeftCLM ℂ (grazingFourierPolynomial v) (faceFlatComplexFourier g) := by
    apply SchwartzMap.ext
    intro z
    simp only [faceFlatComplexFourier_eq_grazing, SchwartzMap.smulLeftCLM_apply_apply hR, smul_eq_mul]
    exact grazingFourierPolynomial_transform v g z
  refine ⟨hR, fun X => ?_⟩
  change faceFlatComplexFourier
      (SchwartzMap.smulLeftCLM ℂ (grazingFourierPolynomial v) (faceFlatComplexFourier g)) (-X) = _
  rw [← hTransform, pilotGrazingFourier_inversion]
  exact grazingFourierWord_apply v g a hg X

end QG.Scalar.Measurements.Stations
