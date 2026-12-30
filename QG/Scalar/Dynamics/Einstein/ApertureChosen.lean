import QG.Scalar.Fields.Newton.Activation.HighSignedRate
import QG.Scalar.Dynamics.Einstein.ScheduledPlanck
import QG.Scalar.Dynamics.Radiation.ApertureData

/-! Retain the two rounded operators together with the band, the
seven Planck curves and the physical angular test of the chosen trial. -/

noncomputable section
open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Witness Scattering Fields Canonical.RadialDelay QG.Scalar.Integration QG.Scalar.Integration.RegisteredContinuation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

open Radiation.Aperture
open QG.Scalar.Laboratory (newtonWindowCost)

/-- The two-profile maximum inside the measured rate already pays the whole exterior of
this trial, including every fixed derivative order. -/
theorem ApertureSchedule.exterior_windows {c : Constants} {a C : ℝ}
    {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {W : Windows} {m : ℕ} {F : Canonical.CellRegion.Profiles}
    (schedule : ApertureSchedule c a (fun j => b j) ℓ C W m F)
    {E : ScheduleInputs} {cost base : ℕ → ℝ} {price : ℕ → ℕ → ℝ}
    (windows : WindowTests E (newtonWindowCost cost
      (highStageRate (highSignedRate c C ℓ a b base) price)) W m) :
    WindowTests E (newtonWindowCost cost
      (highStageRate base (highProfileExteriorCost c a F))) W m := by
  let rate := highSignedRate c C ℓ a b base
  have hw := high_stage_windows (old := rate) (price := price) windows (fun _ => le_abs_self _)
  intro r hr j
  have h₀ : 0 ≤ highStageRate base (highProfileExteriorCost c a F) j := by
    unfold highStageRate
    positivity
  have bound := (schedule.bound (fun G => highStageRate base (highProfileExteriorCost c a G) j)).trans
    (high_signed_rate_aperture (rate := rate) (le_abs_self (rate j)))
  refine ⟨le_trans ?_ (hw r hr).1, (hw r hr).2⟩
  exact max_le_max le_rfl (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ((abs_of_nonneg h₀).trans_le bound)) (by positivity)))

/-- Install the trial without forgetting the saturation polynomial
of either rounding. The Taylor budget is the pre-delay budget. -/
theorem aperture_chosen_trial {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C : ℝ}
    (h : ApertureTrial S.fit b ℓ C)
    (chosen : S.fit.region.profiles = selectedAperture c S.blocks.a (fun j => b j) ℓ C)
    (hC : 0 < C) (hb : Tendsto b atTop atTop) (slow : ∀ᶠ j in atTop, b j ≤ j)
    (hℓ : Tendsto ℓ atTop atTop) (ha : S.blocks.a ≤ 1)
    (margin : newtonOpeningBudget c * Real.sqrt S.blocks.a ≤ min 1 (c.mass^3/230400))
    {E : ScheduleInputs}
    (tests : WindowTests E (newtonWickCost c S.blocks.a (fun j => b j) ℓ)
      S.design.windows S.blocks.trialPower)
    {cost base : ℕ → ℝ} {price : ℕ → ℕ → ℝ}
    (windows : WindowTests E (newtonWindowCost cost
      (highStageRate (highSignedRate c C ℓ S.blocks.a b base) price))
      S.design.windows S.blocks.trialPower) :
    ∃ trial : Trial S.fit completedSectors b ℓ C, Angular S.design trial.stages ∧
      Scheduled.Band S.design trial.stages completedSectors ∧
      Scheduled.Curves (b := b) S.design trial.stages := by
  have paid : ∀ᶠ r in atTop,
      newtonWickCost c S.blocks.a (fun j => b j) ℓ (S.design.windows.stage r) ≤ r :=
    (eventually_ge_atTop ((2 : ℝ)^S.blocks.trialPower)).mono fun r hr => (tests r hr).1
  have exterior := (h.schedule chosen).exterior_windows windows
  obtain ⟨trial,angular⟩ := trial_of_prices S h chosen hC hb hℓ paid margin exterior
  have taylor : newtonTaylorBudget c * Real.sqrt S.blocks.a ≤ min 1 trial.stages.b₀ :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans trial.margin
  exact ⟨trial,angular,
    Scheduled.band S.design trial.stages completedSectors trial.controls hC trial.unbounded rfl
      taylor (hℓ.eventually_ge_atTop 1) trial.cost,
    Scheduled.curves (b := b) S.design trial.stages trial.bounds trial.controls hC ha
      trial.margin hb slow hℓ completedSectors rfl⟩

end QG.Scalar.Dynamics.Einstein
