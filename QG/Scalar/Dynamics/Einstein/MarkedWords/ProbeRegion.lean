import QG.Scalar.Dynamics.Einstein.MarkedWords.CutProbe

/-! Active regions for one Schwartz probe or one of its frequency pieces. -/

noncomputable section

open MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.BodyPlacement
open QG.Scalar.Fields

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

def ProbeLocal (c : Constants) (f : Amp) (V : Set Space3) : Prop :=
  ∀ t : ℝ, ∀ g : Amp, Amplitude g → (∀ᵐ k ∂volume, k ∈ V → g k = 0) → ∀ v,
    (lateShear c).W completedSectors whiteBasis (t • f) (completedSectors.displacement g v) =
      completedSectors.displacement g ((lateShear c).W completedSectors whiteBasis (t • f) v)

def probeBand (c : Constants) (C d α β : ℝ) : Set Space3 :=
  {k | frequency c k ∈ Icc (d^(-α)/C) (C*d^(-β))}

theorem probeBand_measurable (c : Constants) (C d α β : ℝ) :
    MeasurableSet (probeBand c C d α β) :=
  (measurable_const.mul measurable_norm) measurableSet_Icc

end QG.Scalar.Dynamics.Radiation
