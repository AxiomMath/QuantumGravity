import QG.Scalar.Integration.Propagation.RegisteredPlanckTrials

/-! The two rounded decisions, the band and all seven short curves
of one fit, selected before either delay continuation. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredContinuation

open ScalarModel Boson Witness Scattering Fields

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

open Canonical Canonical.RadialDelay

/-- The operator tested on the incident ray is also the operator
whose joint resolution gives the physical fitted spectrum. -/
structure ChosenTrial {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {ϑ : LogMass.Cutoff} {V : CellReserve.Data x M ϑ} {d : Design c M}
    (fit : UpperClock.Fit d V) (sec : Sectors x.H) (b : ℕ → ℕ) (widths : ℕ → ℝ) (C : ℝ) where
  stages : EinsteinStages fit.region (fun j => b j) widths C
  bounds : TrialShellBounds x.F.energy (stages.rows d)
    (c.mass * V.blocks.a) (24 * (c.mass / 4800) / c.mass)
  trial : RegisteredShellFineTrial (d := d) (V := V) fit.region bounds
  resolution : fit.flat = trial.joint
  controls : stages.controls
  saturation : stages.b₀ = c.mass^3/230400
  positive : 0 < C
  unbounded : Tendsto (fun j => (b j : ℝ)) atTop atTop
  width : Tendsto widths atTop atTop
  cost : ∀ᶠ r in atTop, newtonWickCost c V.blocks.a (fun j => b j) widths (d.windows.stage r) ≤ r
  margin : newtonOpeningBudget c * Real.sqrt V.blocks.a ≤ min 1 stages.b₀
  band : TrialPlanckBand d stages sec
  curves : TrialPlanckTrials (b := b) d stages

/-- Choose the Taylor cap once. One elimination of the controlled
trial supplies the signed band, the fitted resolution and every
moving centre on the calibration segments. -/
theorem exists_trial_cap (c : Constants) :
    ∃ a₀ ∈ Ioc (0 : ℝ) 1, ∀ {A : CollisionData} (S : RadialRegistration.Selection c A),
    S.blocks.a ≤ a₀ → ∀ {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ},
    0 < C → Tendsto b atTop atTop → (∀ᶠ j in atTop, b j ≤ j) → Tendsto widths atTop atTop →
    ∀ {E : ScheduleInputs},
      WindowTests E (newtonWickCost c S.blocks.a (fun j => b j) widths)
        S.design.windows S.blocks.trialPower →
      HasControlledEinsteinTrial (fun j => b j) widths C S.fit →
      Nonempty (ChosenTrial S.fit completedSectors b widths C) := by
  obtain ⟨a₀, ha₀, small⟩ := exists_trialOrderedTaylorScale c (newtonOpeningBudget c)
  refine ⟨min a₀ 1, ⟨lt_min ha₀ zero_lt_one, min_le_right _ _⟩, ?_⟩
  intro A S ha b widths C hC ht hslow hL E tests supplied
  obtain ⟨P, G, T, hT, ctrl⟩ := supplied
  obtain ⟨ha₁, ha₂⟩ := le_min_iff.mp ha
  have margin := small ⟨S.fit.region.a_pos, ha₁⟩ P ctrl
  have taylor : newtonTaylorBudget c * Real.sqrt S.blocks.a ≤ min 1 P.b₀ :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans margin
  have hβ : Tendsto (fun j => (b j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  have paid : ∀ᶠ r in atTop,
      newtonWickCost c S.blocks.a (fun j => b j) widths (S.design.windows.stage r) ≤ r :=
    (eventually_ge_atTop ((2 : ℝ)^S.blocks.trialPower)).mono fun r h => (tests r h).1
  exact ⟨⟨P, G, T, hT, ctrl, ctrl.b₀_eq, hC, hβ, hL, paid, margin,
    trialPlanckBand S.design P completedSectors ctrl hC hβ rfl taylor
      (hL.eventually_ge_atTop 1) paid,
    trialPlanckTrials (b := b) S.design P G ctrl hC ha₂ margin ht hslow hL completedSectors rfl⟩⟩

end QG.Scalar.Integration.RegisteredContinuation
