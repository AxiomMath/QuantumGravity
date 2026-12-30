import QG.Scalar.Laboratory.Controls.LabTerminalRead

/-! Accessibility of the exact quantum terminal on a located rail. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Recognition
open private sliceSupport_cell from QG.Scalar.Laboratory.Controls.LabOpeningLocality

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]

theorem locatedTerminal_exists (A : OscFrame w ι) (I : Rails ι) (W : Writers ι)
    {d : ℝ} {F : ι → Slice} {p : Space3} (hA : StationAxes A d F)
    (hI : located F I p d) :
    ∃ B : Channel x.H (Register Report), Terminal A I W true B ∧
      Accessible (supportedLabels x (Metric.ball p d)) B.pull := by
  obtain ⟨B, hB⟩ := QG.Scalar.Laboratory.labTerminal_exists A I W true
  refine ⟨B, hB, QG.Scalar.Laboratory.labTerminal_accessible_supportedLabels A hB hA ?_⟩
  intro i hi
  change i ∈ Set.range (Function.uncurry I) at hi
  obtain ⟨⟨a, b⟩, rfl⟩ := hi
  exact sliceSupport_cell hA.1 (hI.2 a b).1

end QG.Scalar.Measurements.Laboratory
