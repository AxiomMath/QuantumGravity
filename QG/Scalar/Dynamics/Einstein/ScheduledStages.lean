import QG.Scalar.Dynamics.Radiation.LargeApertureStages
import QG.Scalar.Fields.Newton.Activation.HighTrialSchedule

/-! `sp:II:generators`. Use the paid aperture of the registered trial at the one projection
needed in the inner and exterior comparisons. -/

namespace QG.Scalar.Dynamics.Einstein.Scheduled

open ScalarModel Canonical.RadialDelay Radiation.Aperture

set_option autoImplicit false

/-- The installed schedule at the binder order of Fields.high_trial_schedule. -/
theorem schedule {c : Constants} {x : Realized c} {W : Windows} {a C : ℝ} {m : ℕ}
    {A : Canonical.CellRegion.Data x W a m} {b ℓ : ℕ → ℝ} (P : Stages A b ℓ C) :
    ApertureSchedule c a b ℓ C W m A.profiles :=
  P.schedule

end QG.Scalar.Dynamics.Einstein.Scheduled
