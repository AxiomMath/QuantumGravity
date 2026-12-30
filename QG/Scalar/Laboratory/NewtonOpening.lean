import QG.Scalar.Laboratory.NewtonOpeningBills
import QG.Scalar.Laboratory.NewtonOpeningPhase
import QG.Scalar.Fields.Reconstruction.ReadingTransfer

/-! Newton calibration from the opening energy and terminal field RMS estimates. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel

variable {c : Constants} {x : Realized c}

/-- A marked field estimate on the physical one-kick history gives the
terminal estimate on that very launch and wait. -/
theorem newton_terminal_rms_of_marked (w : Field x) (B : QG.Canonical.Background x)
    {z h : Label}
    (hMark : ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0), ∀ ε > (0 : ℝ),
      ∀ᶠ L : ℝ in atTop,
        Fields.MarkedFieldRms w B L ε [(y.1 • z, y.2)] (amplitude c.hbar h)) :
    NewtonTerminalRMS w B z h := by
  filter_upwards [hMark] with y hs
  intro ε hε
  filter_upwards [hs ε hε] with L hL
  have terminal := hL [(y.1 • z, y.2)] (Or.inr
    ⟨0, by simp, 1, ⟨zero_le_one, le_rfl⟩, by simp [prefixAt]⟩)
  simpa [run, launch, QG.Canonical.follow, newtonFlowPhase] using terminal

/-- The opening operator bill and seven terminal probe estimates suffice
for both Newton calibration outputs at the common field and background. -/
theorem newton_calibration_of_kicks_and_terminal_rms (w : Field x)
    (B : QG.Canonical.Background x) (kicks : NewtonKicks w B)
    (rays : ∀ p q f e, calibrationData p q f e → NewtonCalibrationTerminalRMS w B p q f e) :
    MeasuredG w c.G ∧ QG.Canonical.signedTensor w :=
  newton_calibration_of_limits w
    (fun p q f e h => newton_calibration_timing_of_terminal_rms w B h (rays p q f e h))
    (fun p _ _ _ _ => newton_ray_energy_limit_of_kicks kicks (momentumPulse p))
    (fun p q f _ _ => newton_charge_of_kicks kicks p q f)

end QG.Scalar.Laboratory
