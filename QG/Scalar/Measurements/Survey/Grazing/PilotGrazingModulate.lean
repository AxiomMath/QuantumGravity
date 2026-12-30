import QG.Scalar.Measurements.Survey.Apparatus.PilotOddCartesian

/-! Smooth modulation in the normalized grazing packet coordinates. -/

noncomputable section

open QG.ScalarModel
open scoped ContDiff SchwartzMap

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory.NativePilotAdmission
open private carrierPhase_smooth carrierPhase_partial from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor

set_option autoImplicit false

/-- Translate the aperture to the packet centre and insert its physical carrier. -/
def pilotGrazingModulate (l : ℝ) (y p : Space3) (f : 𝓢(Space3, ℂ)) (x : Space3) : ℂ :=
  grazingCarrierPhase (l^2 • p) (x-y) * f (l • (x-y))

theorem pilotGrazingModulate_smooth (l : ℝ) (y p : Space3) (f : 𝓢(Space3, ℂ)) :
    ContDiff ℝ ∞ (pilotGrazingModulate l y p f) := by
  have hPhase : ContDiff ℝ ∞ (fun x : Space3 => grazingCarrierPhase (l^2 • p) (x-y)) := by
    simpa only [one_smul, neg_add_eq_sub] using carrierPhase_smooth (-y) (l^2 • p) 1
  exact hPhase.mul ((f.smooth ⊤).comp ((contDiff_id.sub contDiff_const).const_smul l))

theorem pilotGrazingModulate_partial (l : ℝ) (y p : Space3) (f : 𝓢(Space3, ℂ)) (i : Axis) (x : Space3) :
    grazingD i (pilotGrazingModulate l y p f) x =
    grazingCarrierPhase (l^2 • p) (x-y) * ((l:ℂ)^2 * Complex.I * (p i:ℂ) * f (l • (x-y)) +
      (l:ℂ) * grazingD i f (l • (x-y))) := by
  let W (z : Space3) := grazingCarrierPhase (l^2 • p) (z-y)
  let E (z : Space3) := f (l • (z-y))
  have hW : ContDiff ℝ ∞ W := by
    simpa only [W, one_smul, neg_add_eq_sub] using carrierPhase_smooth (-y) (l^2 • p) 1
  have hWd : grazingD i W x = W x * (Complex.I * ((l : ℂ)^2 * (p i : ℂ))) := by
    rw [← Complex.ofReal_pow]
    simpa only [W, grazingD, one_smul, neg_add_eq_sub, Complex.ofReal_one, mul_one,
      PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul] using
      carrierPhase_partial (-y) (l^2 • p) x 1 i
  have hE : ContDiff ℝ ∞ E := (f.smooth ⊤).comp ((contDiff_id.sub contDiff_const).const_smul l)
  have hEd : grazingD i E x = (l : ℂ) * grazingD i f (l • (x-y)) := by
    let A : Space3 →L[ℝ] Space3 := l • ContinuousLinearMap.id ℝ Space3
    have hArg : HasFDerivAt (fun z : Space3 => l • (z-y)) A x := by
      change HasFDerivAt (fun z => A (z-y)) A x
      exact A.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
    have hx := ((f.smooth ⊤).differentiable (by simp) (l • (x-y))).hasFDerivAt.comp x hArg
    change HasFDerivAt E _ x at hx
    rw [grazingD, hx.fderiv]
    change fderiv ℝ (⇑f) (l • (x-y)) (l • axis i) = _
    rw [map_smul, Complex.real_smul]
    rfl
  change grazingD i (fun z => W z * E z) x = _
  rw [grazingD_mul i hW hE, hWd, hEd]
  change W x * ((l : ℂ) * grazingD i f (l • (x-y))) +
      E x * (W x * (Complex.I * ((l : ℂ)^2 * (p i : ℂ)))) =
    W x * ((l : ℂ)^2 * Complex.I * (p i : ℂ) * E x + (l : ℂ) * grazingD i f (l • (x-y)))
  ring

end QG.Scalar.Measurements.Stations
