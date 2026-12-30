import QG.Scalar.Scattering.Radial.RadialMotionCore
import QG.Boson.WhiteActions

/-! Spatial characters, scalar parity, momentum reversal and rotations
on the original labels of the ordered marks. -/

noncomputable section
namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel Boson

def label : RadialMotion → Amp → Amp
  | .sign => signAmp
  | .mate => ScalarModel.realMate
  | .spatial y => spaceAmp y
  | .rotate A _ => transformAmp A

theorem label_valid (M : RadialMotion) {f : Amp} (hf : Amplitude f) :
    Amplitude (M.label f) := by
  cases M with
  | sign => exact sign_valid hf
  | mate => exact mate_valid hf
  | spatial y => exact space_valid y hf
  | rotate A _ => exact transform_valid A hf

end QG.Scalar.Scattering.RadialMotion
