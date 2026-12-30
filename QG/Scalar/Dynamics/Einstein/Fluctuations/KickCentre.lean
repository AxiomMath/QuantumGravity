import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleLabel
import QG.Scalar.Dynamics.Einstein.Fluctuations.DriftWeight
import QG.Scalar.Dynamics.Einstein.Fluctuations.KickControl
import QG.Boson.LabelShift

/-! The actual displaced centre and its quadratic multiplier depend
only on the incident L² class. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false

variable {c : Constants} {l : ℝ} {f g : Amp}

def scaleKickCentre (A : Shear c) (l : ℝ) (f : Amp) : Amp :=
  if hl : 0 < l then responseLargeKickCenterLabel A hl f else f

theorem scale_kick_congr (A : Shear c) (hl : 0 < l) (hf : Amplitude f) (hg : Amplitude g)
    (he : f =ᵐ[volume] g) :
    scaleKickCentre A l f =ᵐ[volume] scaleKickCentre A l g ∧
      scaleKickForm A l f = scaleKickForm A l g := by
  have hShift := shift_congr (dilate_valid hl (line_valid hf l))
    (dilate_valid hl (line_valid hg l)) (dilate_congr_amp hl (he.const_smul (l : ℂ)))
  simp only [scaleKickCentre,scaleKickForm,dite_eq_left hl,responseLargeKickCenterLabel,
    responseLargeKickQuadratic,hShift]
  exact ⟨he.add EventuallyEq.rfl,trivial⟩

end QG.Scalar.Fields
