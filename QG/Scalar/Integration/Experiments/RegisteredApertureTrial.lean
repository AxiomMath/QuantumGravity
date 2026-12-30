import QG.Scalar.Dynamics.Einstein.ApertureChosen
import QG.Scalar.Dynamics.Radiation.LargeRadiationStage

noncomputable section

namespace QG.Scalar.Integration.Marked

open Filter
open ScalarModel Boson Fields Scattering QG.Scalar.Dynamics QG.Scalar.Dynamics.Radiation
open RegisteredContinuation (WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- Install the angular trial and retain the stage prices on the same Newton windows. -/
theorem aperture_trial_prices {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (h : Einstein.ApertureTrial S.fit b ℓ C₀)
    (chosen : S.fit.region.profiles = Einstein.selectedAperture c S.blocks.a (fun j => b j) ℓ C₀)
    (hC : 0 < C₀) (hb : Tendsto b atTop atTop) (hℓ : Tendsto ℓ atTop atTop)
    (ha : S.blocks.a ≤ 1)
    {E : ScheduleInputs}
    (wick : WindowTests E (newtonWickCost c S.blocks.a (fun j => b j) ℓ)
      S.design.windows S.blocks.trialPower)
    (margin : newtonOpeningBudget c * Real.sqrt S.blocks.a ≤ min 1 (c.mass^3/230400))
    (slow : ∀ᶠ j in atTop, b j ≤ j)
    (cost old : ℕ → ℝ) (price : ℕ → ℕ → ℝ)
    (windows : WindowTests E (newtonWindowCost cost
      (highStageRate (highSignedRate c C₀ ℓ S.blocks.a b old) (broadThinJointCost ℓ price)))
      S.design.windows S.blocks.trialPower) :
    ∃ trial : Aperture.Trial S.fit completedSectors b ℓ C₀,
      Aperture.Angular S.design trial.stages ∧
      Einstein.Scheduled.Band S.design trial.stages completedSectors ∧
      Einstein.Scheduled.Curves (b := b) S.design trial.stages ∧
      let rate := highStageRate (highSignedRate c C₀ ℓ S.blocks.a b old) (broadThinJointCost ℓ price)
      WindowTests E (newtonWindowCost cost rate) S.design.windows S.blocks.trialPower ∧
      (∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a b old j ≤ |rate j|) ∧
      (∀ᶠ j in atTop, broadThinCost b ℓ j ≤ |rate j|) ∧
      WindowTests E (newtonWindowCost cost (highStageRate (highSignedRate c C₀ ℓ S.blocks.a b old) price))
        S.design.windows S.blocks.trialPower ∧
      WindowTests E (newtonWindowCost cost old) S.design.windows S.blocks.trialPower := by
  obtain ⟨trial, angular, band, curves⟩ :=
    Einstein.aperture_chosen_trial S h chosen hC hb slow hℓ ha margin wick windows
  refine ⟨trial, angular, band, curves, ?_⟩
  intro rate
  let signed := highSignedRate c C₀ ℓ S.blocks.a b old
  obtain ⟨signedBound, thinBound, regularWindows⟩ :=
    radiation_stage_prices (C₀ := C₀) (a := S.blocks.a) (old := old) (price := price)
      hℓ slow windows
  have signedWindows := high_stage_windows (old := signed) (price := price)
    regularWindows (fun j => le_abs_self _)
  refine ⟨windows, signedBound, thinBound, regularWindows, ?_⟩
  exact high_stage_windows (price := highRawCost c S.blocks.a b ℓ) signedWindows
    (fun j => high_signed_rate_raw (c := c) (C₀ := C₀) (le_abs_self (signed j)))

end QG.Scalar.Integration.Marked
