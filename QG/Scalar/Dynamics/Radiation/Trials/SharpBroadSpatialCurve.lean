import QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
import QG.Scalar.Geometry.Dirichlet.PositionOrbit
import QG.Boson.LabelBounds

/-! Label validity and continuity along a spatial translation orbit. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson QG.Scalar.Geometry
open private amplitude_translate from QG.Scalar.Geometry.Dirichlet.PositionOrbit

set_option autoImplicit false

/-- Translating an energy amplitude preserves its label weights and gives
a continuous curve in the corresponding amplitude spaces. -/
theorem broad_spatial_curve (c : Constants) {y : Amp}
    (hf : Amplitude (toAmp c y)) (hw : ∀ m, Amplitude (weightAmp (labelWeight m) (toAmp c y)))
    (j : Axis) :
    let f (s : ℝ) := toAmp c (DS.translate (s • axis j) y)
    (∀ s, Amplitude (f s)) ∧ (∀ s m, Amplitude (weightAmp (labelWeight m) (f s))) ∧
    ∀ m, ContinuousAt (fun s => ampLp (weightAmp (labelWeight m) (f s))) 0 := by
  intro f
  have he (s : ℝ) : f s = DS.translate (s • axis j) (toAmp c y) := by
    funext k i
    simp only [f, toAmp, weightedAmp, DS.translate, Pi.smul_apply, Complex.real_smul,
      smul_eq_mul, mul_left_comm]
  have hWeight (s : ℝ) (m : ℕ) : weightAmp (labelWeight m) (f s) =
      DS.translate (s • axis j) (weightAmp (labelWeight m) (toAmp c y)) := by
    rw [he]
    funext k i
    simp only [weightAmp, DS.translate, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro s
    rw [he]
    exact amplitude_translate hf _
  · intro s m
    rw [hWeight]
    exact amplitude_translate (hw m) _
  · intro m
    have hPath : Continuous (fun s : ℝ => s • axis j) := continuous_id.smul continuous_const
    simpa only [Function.comp_def, hWeight] using
      ((ampLp_translate_continuous (hw m)).comp hPath).continuousAt (x := (0 : ℝ))

end QG.Scalar.Dynamics.Radiation
