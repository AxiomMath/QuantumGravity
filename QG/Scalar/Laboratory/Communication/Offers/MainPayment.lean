import QG.Scalar.Laboratory.Communication.Offers.MainBlank
import QG.Scalar.Laboratory.Communication.Offers.RunningPreset
import QG.Scalar.Laboratory.Communication.Offers.RunBounds
import QG.Scalar.Laboratory.Communication.Offers.MainTiming
import QG.Scalar.Laboratory.Communication.Offers.ProgrammeDebit

/-! The programme bill for the actual guarded main instrument. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory.RunningPreset

open ScalarModel ScalarModel.Lab Canonical.Timing
open Canonical.InstalledSupply (Frame)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n m d q steps : ℕ}
  {δ : ℝ} {E : Equipment w (physicalS j) n} {U : Canonical.Timing.StockBand E.modes j δ}
  {F : Canonical.Spares.Frame U.D m} {physical : Frame U F q}
  {Z : Aperture w j d} {install : Program → State x.H} {σ : State x.H} {s : Program}

local notation "S" => physicalS j

/-- The guarded main programme pays the blank, clock and signed charge
requirements on the original installed stock and physical opening. -/
theorem main_payment (P : RunningPreset E U physical Z steps install σ (.inl s) (install s))
    (hBounds : RunBounds j n δ) (t : ℝ) (ht : |t - offer s S n| ≤ 0.01 * cell S n) :
    Canonical.Timing.programDebit (E.apparatus install) s j n δ t :=
  E.programDebit_of_charge U P.installed install s ht hBounds.nonneg hBounds.unit hBounds.scale
    P.stock (P.dated.main_blank hBounds.div ht hBounds.nonneg hBounds.budget)
    (P.dated.main_timing hBounds.div ht hBounds.tail) P.charge

end QG.Scalar.Measurements.Laboratory.RunningPreset
