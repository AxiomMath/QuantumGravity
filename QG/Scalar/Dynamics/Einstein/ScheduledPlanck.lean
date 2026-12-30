import QG.Scalar.Dynamics.Einstein.ScheduledStages
import QG.Scalar.Dynamics.Radiation.TrialSpecialization
import QG.Scalar.Dynamics.Radiation.ClosingListApertureValues
import QG.Scalar.Integration.Propagation.RegisteredChosenTrial

/-! The Planck band and all calibrated curves at the paid aperture. -/

noncomputable section

open Filter
open QG.Scalar.Dynamics.Radiation.Aperture

namespace QG.Scalar.Dynamics.Einstein.Scheduled

open ScalarModel Boson Recognition Canonical.RadialDelay Scattering Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- The fitted Planck band for the ordered row centred at its own physical scalar. -/
def Band :
    ∀ {c : Constants} {x : Realized c} {M : UpperMesh} {a C₀ : ℝ}
      {m : ℕ} {b ℓ : ℕ → ℝ} (d : Design c M) {A : Canonical.CellRegion.Data x d.windows a m}
      (_P : Stages A b ℓ C₀) (_S : Sectors x.H), Prop :=
  @(trial_proof% TrialPlanckBand [EinsteinStages ↦ Stages, high_trial_schedule ↦ schedule, newtonDyadValue ↦ dyadValue])

/-- The installed schedule supplies the physical exterior estimates on the fitted band. -/
theorem band :
    ∀ {c : Constants} {x : Realized c} {M : UpperMesh} {a C₀ : ℝ}
      {m : ℕ} {b ℓ : ℕ → ℝ} (d : Design c M) {A : Canonical.CellRegion.Data x d.windows a m}
      (P : Stages A b ℓ C₀) (S : Sectors x.H)
      (_hP : P.controls) (_hC : 0 < C₀) (_hb : Tendsto b atTop atTop)
      (_hFree : x.F = S.fock c.hbar)
      (_hSmall : newtonTaylorBudget c * Real.sqrt a ≤ min 1 P.b₀)
      (_hℓ : ∀ᶠ j in atTop, 1 ≤ ℓ j)
      (_hCost : ∀ᶠ r in atTop, newtonWickCost c a b ℓ (d.windows.stage r) ≤ r),
      Band d P S :=
  @(trial_proof% trialPlanckBand [TrialPlanckBand ↦ Band, EinsteinStages ↦ Stages, high_trial_schedule ↦ schedule, newtonDyadValue ↦ dyadValue])

/-- The Planck estimate on the calibrated short curves at all moving centres. -/
def Curves :
    ∀ {c : Constants} {x : Realized c} {M : UpperMesh} {a C₀ : ℝ}
      {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M) {A : Canonical.CellRegion.Data x d.windows a m}
      (_P : Stages A (fun j => b j) ℓ C₀), Prop :=
  @(trial_proof% TrialPlanckTrials [EinsteinStages ↦ Stages, high_trial_schedule ↦ schedule, newtonDyadValue ↦ dyadValue])

/-- The paid aperture preserves the short-curve estimate on the calibrated trials. -/
theorem curves :
    ∀ {c : Constants} {x : Realized c} {M : UpperMesh} {a C₀ : ℝ}
      {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M) {A : Canonical.CellRegion.Data x d.windows a m}
      (P : Stages A (fun j => b j) ℓ C₀)
      (_G : TrialShellBounds x.F.energy (P.rows d) (c.mass*a) (24*(c.mass/4800)/c.mass))
      (_hP : P.controls) (_hC : 0 < C₀) (_ha : a ≤ 1)
      (_hSmall : newtonOpeningBudget c * Real.sqrt a ≤ min 1 P.b₀)
      (_hb : Tendsto b atTop atTop) (_hslow : ∀ᶠ j in atTop, b j ≤ j)
      (_hℓ : Tendsto ℓ atTop atTop) (S : Sectors x.H) (_hFree : x.F = S.fock c.hbar),
      Curves d P :=
  @(trial_proof% trialPlanckTrials
    [EinsteinStages ↦ Stages, high_trial_schedule ↦ schedule, newtonDyadValue ↦ dyadValue, TrialPlanckTrials ↦ Curves])

end QG.Scalar.Dynamics.Einstein.Scheduled
