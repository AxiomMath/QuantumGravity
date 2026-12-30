import QG.Scalar.Dynamics.Einstein.MarkedWords.ShellFamily
import QG.Scalar.Dynamics.Einstein.MarkedWords.LabelTail

/-! The single linear cutoff used through the response impulse.
All the nonlinear frequencies are below the fixed shear edge. -/

noncomputable section

open Filter Set
open QG.ScalarModel QG.Boson QG.Scalar.Fields

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

def probeLeg (c : Constants) (z : Label) (a : ProbePoint) : Amp :=
  a.b • dilate a.L (amplitude c.hbar z)

def cutProbeLeg (c : Constants) (z : Label) (d : ℝ) (a : ProbePoint) : Amp :=
  {k : Space3 | ‖k‖ ≤ d^(2/25:ℝ)}.indicator (probeLeg c z a)

def cutProbe (c : Constants) (z : Label) (d : ℝ) (a : ProbePoint) :
    Unitary completedHilbert completedHilbert :=
  (lateShear c).W completedSectors whiteBasis (cutProbeLeg c z d a)

theorem probeLeg_valid {c : Constants} (z : Label) (a : ProbePoint) :
    Amplitude (probeLeg c z a) :=
  line_valid (dilate_valid (zero_lt_one.trans_le a.hL) (amplitude_valid c.quantum z)) a.b

open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights

theorem cutProbeLeg_valid {c : Constants} (z : Label) (d : ℝ) (a : ProbePoint) :
    Amplitude (cutProbeLeg c z d a) :=
  amplitude_indicator (probeLeg_valid z a) (measurableSet_le measurable_norm measurable_const)

end QG.Scalar.Dynamics.Radiation
