import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingModulate

/-! Cube-supported cutoff of a modulated Schwartz aperture. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Metric QG.ScalarModel QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff SchwartzMap

set_option autoImplicit false

def pilotGrazingInnerCut : ContDiffBump (0 : Space3) :=
  ⟨1/5,1/4,by norm_num,by norm_num⟩
def pilotGrazingInnerAperture (l D : ℝ) (y p z : Space3) (a : ℂ) (f : 𝓢(Space3, ℂ)) (X : Space3) : ℂ :=
  a * ((pilotGrazingInnerCut X:ℝ):ℂ) * pilotGrazingModulate l y p f (z + D • X)

theorem pilotGrazingInnerAperture_smooth (l D : ℝ) (y p z : Space3) (a : ℂ) (f : 𝓢(Space3, ℂ)) :
  ContDiff ℝ ∞ (pilotGrazingInnerAperture l D y p z a f) := by
  unfold pilotGrazingInnerAperture
  have hCut : ContDiff ℝ ∞ (fun X : Space3 => (pilotGrazingInnerCut X : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp pilotGrazingInnerCut.contDiff
  have hAffine : ContDiff ℝ ∞ (fun X : Space3 => z + D • X) :=
    contDiff_const.add (contDiff_id.const_smul D)
  exact (contDiff_const.mul hCut).mul ((pilotGrazingModulate_smooth l y p f).comp hAffine)

theorem pilotGrazingInnerAperture_support (l D : ℝ) (y p z : Space3) (a : ℂ) (f : 𝓢(Space3, ℂ)) :
  ∀ X ∈ tsupport (pilotGrazingInnerAperture l D y p z a f), ∀ i : Fin 3, |X i| ≤ 1/3 := by
  have hSubset : tsupport (pilotGrazingInnerAperture l D y p z a f) ⊆
      tsupport (pilotGrazingInnerCut : Space3 → ℝ) := by
    apply closure_mono
    intro X hX
    simp only [Function.mem_support] at *
    intro hZero
    exact hX (by simp [pilotGrazingInnerAperture, hZero])
  intro X hX i
  have hBall := hSubset hX
  rw [pilotGrazingInnerCut.tsupport_eq] at hBall
  have hNorm : ‖X‖ ≤ (1 : ℝ) / 4 := mem_closedBall_zero_iff.mp hBall
  have hi : |X i| ≤ ‖X‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le X i
  exact hi.trans (hNorm.trans (by norm_num))

end QG.Scalar.Measurements.Stations
