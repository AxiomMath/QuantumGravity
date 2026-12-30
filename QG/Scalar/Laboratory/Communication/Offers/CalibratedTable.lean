import QG.Scalar.Laboratory.Communication.Offers.RunningTable
import QG.Scalar.Laboratory.Communication.Offers.ExtraTests
import QG.Scalar.Laboratory.Communication.Offers.GridPlacement

/-! The running table supplies the original supplementary calibrations. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory.RunningTable

open ScalarModel ScalarModel.Lab Canonical.Timing

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n d q steps : ℕ} {C δ : ℝ}
  {E : Equipment w (physicalS j) n} {U : Canonical.Timing.StockBand E.modes j δ} {Z : Aperture w j d}

theorem calibrated (T : RunningTable E U q Z steps) (hBounds : RunBounds j n δ)
    (hC : StageLighting.control ≤ C) :
    Canonical.Timing.calibrations T.apparatus U T.F T.σ T.physical
      (StageParity.drive U.D (physicalS j)) StageTemplates.library Z n q steps C T.shots := by
  refine ⟨StageLayout.side, ?_⟩
  intro z hLocal
  obtain ⟨hPlacement, hLight, hCells⟩ := E.trial_grid_clauses T.install hC z
  let P := T.run (.inr z)
  exact ⟨hPlacement, PresetTable.means E T.install (.inr z), E.trialGrid z, ⟨hLight, hCells⟩,
    P.R.C, P.R.drive, P.block, T.state (.inr z), P.τ, P.H, P.stock, P.prepared, P.demod,
    P.extra_tests (ρ := fun v => T.state (.inr v)) hBounds hLocal⟩

end QG.Scalar.Measurements.Laboratory.RunningTable
