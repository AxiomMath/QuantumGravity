import QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTTIdentity
import QG.Boson.Labels.Fourier

/-! Fourier conjugation of the Cartesian coordinate and derivative on the complex Schwartz
space, in the radian momentum convention. -/

noncomputable section

open MeasureTheory
open scoped ContDiff FourierTransform InnerProductSpace LineDeriv SchwartzMap

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel Boson.Labels
open private frequencyScale frequencyScale_pos fourierFactor scaleFrequency complexify
  transformSchwartz_formula axis_inner from QG.Boson.Labels.Fourier
open private chart_partial from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor

set_option autoImplicit false
set_option maxHeartbeats 2000000

local notation "Schwartz" => 𝓢(Space3, ℂ)

def grazingComplexFourier : Schwartz →L[ℂ] Schwartz :=
  (fourierFactor : ℂ) •
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleFrequency ∘L
      FourierTransform.fourierCLM ℂ Schwartz)

private theorem grazingComplexFourier_apply (f : Schwartz) (k : Space3) :
    grazingComplexFourier f k = (fourierFactor : ℂ) * (𝓕 f) (frequencyScale⁻¹ • k) := rfl

theorem grazingComplexFourier_real (f : Test) (k : Space3) :
    grazingComplexFourier (complexify f) k = transform f k := by
  rw [grazingComplexFourier_apply, ← transformSchwartz_formula, transformSchwartz_apply]

def grazingSchwartzD (i : Axis) (f : Schwartz) : Schwartz := ∂_{axis i} f

def grazingSchwartzX (i : Axis) : Schwartz →L[ℂ] Schwartz :=
  SchwartzMap.smulLeftCLM ℂ (grazingCoordinate i)

@[simp] theorem grazingSchwartzD_apply (i : Axis) (f : Schwartz) (x : Space3) :
    grazingSchwartzD i f x = grazingD i f x := rfl

@[simp] theorem grazingSchwartzX_apply (i : Axis) (f : Schwartz) (x : Space3) :
    grazingSchwartzX i f x = grazingCoordinate i x * f x := by
  have hg : (grazingCoordinate i).HasTemperateGrowth :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasTemperateGrowth
  exact SchwartzMap.smulLeftCLM_apply_apply hg f x

private theorem coordinate_real (i : Axis) (f : Schwartz) :
    SchwartzMap.smulLeftCLM ℂ (fun x : Space3 => ⟪x, axis i⟫_ℝ) f =
      grazingSchwartzX i f := by
  ext x
  have hg : (fun x : Space3 => ⟪x, axis i⟫_ℝ).HasTemperateGrowth :=
    ((innerSL ℝ).flip (axis i)).hasTemperateGrowth
  rw [grazingSchwartzX_apply, SchwartzMap.smulLeftCLM_apply_apply hg, Complex.real_smul, axis_inner]
  rfl

theorem grazingComplexFourier_D (i : Axis) (f : Schwartz) :
    grazingComplexFourier (grazingSchwartzD i f) =
      Complex.I • grazingSchwartzX i (grazingComplexFourier f) := by
  ext k
  rw [grazingComplexFourier_apply, grazingSchwartzD, SchwartzMap.fourier_lineDerivOp_eq]
  rw [coordinate_real]
  simp only [smul_apply, smul_eq_mul, grazingSchwartzX_apply,
    grazingComplexFourier_apply, PiLp.smul_apply, grazingCoordinate]
  have hne : (frequencyScale : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr frequencyScale_pos.ne'
  push_cast
  push_cast [frequencyScale] at hne ⊢
  field_simp

theorem grazingComplexFourier_X (i : Axis) (f : Schwartz) :
    grazingComplexFourier (grazingSchwartzX i f) =
      Complex.I • grazingSchwartzD i (grazingComplexFourier f) := by
  ext k
  simp only [smul_apply, smul_eq_mul, grazingSchwartzD_apply]
  have hA : (grazingComplexFourier f : Space3 → ℂ) =
      fun y => (fourierFactor : ℂ) * (𝓕 f) (frequencyScale⁻¹ • y) :=
    funext (grazingComplexFourier_apply f)
  rw [hA]
  have hcomp : ContDiff ℝ ∞ (fun y : Space3 => (𝓕 f) (frequencyScale⁻¹ • y)) :=
    ((𝓕 f).smooth ⊤).comp (by fun_prop)
  rw [grazingD_mul i contDiff_const hcomp, grazingD_const, mul_zero, add_zero]
  have hchain := chart_partial ((𝓕 f).differentiable) 0 k frequencyScale⁻¹ i
  simp only [zero_add] at hchain
  change grazingD i (fun y : Space3 => (𝓕 f) (frequencyScale⁻¹ • y)) k =
    (frequencyScale⁻¹ : ℝ) * grazingSchwartzD i (𝓕 f) (frequencyScale⁻¹ • k) at hchain
  rw [hchain, grazingSchwartzD, SchwartzMap.lineDerivOp_fourier_eq]
  rw [coordinate_real, grazingComplexFourier_apply, FourierTransform.fourier_smul]
  simp only [smul_apply, smul_eq_mul]
  generalize (𝓕 (grazingSchwartzX i f)) (frequencyScale⁻¹ • k) = z
  have hne : (frequencyScale : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr frequencyScale_pos.ne'
  push_cast
  push_cast [frequencyScale] at hne ⊢
  field_simp
  ring_nf
  simp [Complex.I_sq]

end QG.Scalar.Laboratory.NativePilotAdmission
