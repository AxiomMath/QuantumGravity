import QG.Scalar.Fields.Newton.Activation.HighInnerProfiles
import QG.Scalar.Dynamics.Einstein.ApertureFamily
import QG.Scalar.Scattering.RegisteredEinsteinTrial

/-! The angular aperture enters the exterior estimates. The inner
Taylor and Gram columns use just the three common radial profiles. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Scattering Canonical.CellRegion Canonical.RadialDelay
open QG.Scalar.Dynamics.Einstein (ApertureSchedule)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {W : Windows} {a C : ℝ} {m : ℕ}
    {A : Canonical.CellRegion.Data x W a m} {b ℓ : ℕ → ℝ} (P : EinsteinStages A b ℓ C)

include P

/-- The installed profile and its two admissible exterior prices. -/
theorem high_trial_schedule : ApertureSchedule c a b ℓ C W m A.profiles :=
  ApertureSchedule.original P.profiles

/-- Inner symbols and operators can retain the installed tolerance. -/
theorem high_trial_inner : A.profiles = highInnerTrialProfiles A.profiles := by
  have h := high_trial_schedule P
  exact high_inner_trial_profiles _ h.step h.turn h.lambda

end QG.Scalar.Fields
