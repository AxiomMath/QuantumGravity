import QG.Canonical.Timing
import QG.Scalar.Laboratory.Communication.Offers.RunningTable
import QG.Scalar.Laboratory.Communication.Offers.GridPlacement
import QG.Scalar.Laboratory.Communication.Offers.MainProgramme

/-! The canonical main runs of a calibrated table. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory.RunningTable

open ScalarModel ScalarModel.Lab
open StageTemplates (library)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n d q steps : ℕ} {C δ : ℝ}
  {E : Equipment w (physicalS j) n} {U : Canonical.Timing.StockBand E.modes j δ}
  {Z : Aperture w j d}

/-- Use the table's common band, drive and aperture for every main
programme, with the calibrated trial shots on that same table. -/
theorem runs_of_calibrated (T : RunningTable E U q Z steps) (hBounds : RunBounds j n δ)
    (hC : StageLighting.control ≤ C) (hc : confined U.E C) (hZ : readBounds Z C)
    (hCal : Canonical.Timing.calibrations T.apparatus U T.F T.σ T.physical
      (StageParity.drive U.D (physicalS j)) library Z n q steps C T.shots) :
    Canonical.Timing.runs library T.apparatus j n q C δ T.shots := by
  refine ⟨QG.Scalar.Laboratory.mainTag_injective, U, hc, T.m, T.F, T.σ, T.physical, T.disjoint,
    StageParity.drive U.D (physicalS j), d, steps, Z, ⟨T.mesh, hZ, T.approx⟩, hCal, ?_⟩
  intro s
  obtain ⟨hJoins, hSeparate, hLast, hMarked, hGrid, hLight, hPrinted⟩ :=
    E.main_grid_clauses T.install hC s
  let P := T.run (.inl s)
  exact ⟨hJoins, hSeparate, E.grid T.install s, hLast, hMarked, hGrid, hLight, hPrinted,
    P.R.C, P.τ, P.H, P.R.drive, P.block, P.prepared, P.demod, P.main_programme hBounds⟩

end QG.Scalar.Measurements.Laboratory.RunningTable
