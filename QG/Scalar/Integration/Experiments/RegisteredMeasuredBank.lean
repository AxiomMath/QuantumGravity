import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitReference
import QG.Scalar.Dynamics.Einstein.Transport.OrbitDelayedTrial

/-! Keep the reference Newton rows, both fitted decisions and one lower
clock through both choices of upper delay. The later upper clock acts
on the actual delayed design. -/

noncomputable section

namespace QG.Scalar.Integration.Marked

open Set ScalarModel Boson Fields Scattering QG.Scalar.Laboratory
open RegisteredSplitting RegisteredNearby RegisteredContinuation
open QG.Scalar.Dynamics.Einstein

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- The physical data chosen before the delay profiles. -/
structure MeasuredReference (c : Constants) (A : CollisionData)
    {n : ℕ} (cube : WickVertexCubeFamily n) (j₀ visible : ℕ) (η δ : ℝ)
    (b : ℕ → ℕ) (widths : ℕ → ℝ) (C : ℝ) where
  S : RadialRegistration.Selection c A
  Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows
  Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a
  trial : ChosenTrial S.fit completedSectors b widths C
  lower : Canonical.LowerClock.Data S.core.fullSignedPackets A
    (trialPhysicalLogCutoff c) canonicalActiveBands (c.mass * S.mesh.B)
  action : FittedFieldAction S.fit
  physical : OrbitDelayLower S lower

variable {c : Constants} {A : CollisionData} {n : ℕ} {cube : WickVertexCubeFamily n}
  {j₀ visible : ℕ} {η δ : ℝ} {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}

/-- These equalities compare the operators before the upper insertion.
The signed clock uses the agreement on the whole physical row. -/
structure MeasuredReference.Retained (R : MeasuredReference c A cube j₀ visible η δ b widths C)
    (S : RadialRegistration.Selection c A)
    (Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows)
    (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a)
    (trial : ChosenTrial S.fit completedSectors b widths C) : Prop where
  mesh : S.mesh = R.S.mesh
  windows : S.design.windows = R.S.design.windows
  lower : HEq S.low R.lower
  flat : S.fit.flat = R.S.fit.flat
  map : S.fit.map = R.S.fit.map
  stages : HEq trial.stages R.trial.stages
  split : HEq Z R.Z
  rows : HEq Y R.Y
  agree : OrbitBankAgreement R.S R.trial S trial
  angular : HighTrialAngular S.design trial.stages ↔ HighTrialAngular R.S.design R.trial.stages

/-- All admissible delays, with the two exact settings in the physical design. -/
abbrev measuredDelays (c : Constants) (A : CollisionData)
    {n : ℕ} (cube : WickVertexCubeFamily n) (j₀ visible : ℕ) (η δ : ℝ)
    (b : ℕ → ℕ) (widths : ℕ → ℝ) (C : ℝ)
    (P : ∀ (S : RadialRegistration.Selection c A)
      (Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows),
      NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a →
      ChosenTrial S.fit completedSectors b widths C → Prop) : Prop :=
  ∀ delay R : ℕ → ℝ, (∀ j : ℕ, delay j ∈ Ioc (0 : ℝ) ((2 : ℝ)^(-(j : ℝ)))) →
    (∀ j : ℕ, (2 : ℝ)^(4*j) ≤ R j) →
  ∃ (S : RadialRegistration.Selection c A)
    (Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows)
    (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a)
    (trial : ChosenTrial S.fit completedSectors b widths C),
    S.design.d = delay ∧ S.design.D = R ∧ P S Z Y trial

private abbrev onMeasuredBank (keep : Bool) (aCap : ℝ)
    (c : Constants) (A : CollisionData)
    {n : ℕ} (cube : WickVertexCubeFamily n) (j₀ visible : ℕ) (η δ : ℝ)
    (b : ℕ → ℕ) (widths : ℕ → ℝ) (C : ℝ)
    (P : ∀ (S : RadialRegistration.Selection c A)
      (Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows),
      NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a →
      ChosenTrial S.fit completedSectors b widths C → Prop) : Prop :=
  match keep with
  | false => measuredDelays c A cube j₀ visible η δ b widths C P
  | true => ∃ R : MeasuredReference c A cube j₀ visible η δ b widths C,
      R.S.blocks.a ≤ aCap ∧
      measuredDelays c A cube j₀ visible η δ b widths C fun S Z Y trial =>
        R.Retained S Z Y trial ∧ P S Z Y trial

variable {keep : Bool} {aCap : ℝ}
    {P Q : ∀ (S : RadialRegistration.Selection c A)
      (Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows),
      NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a →
      ChosenTrial S.fit completedSectors b widths C → Prop}

private theorem onMeasuredBank_intro
    (R : MeasuredReference c A cube j₀ visible η δ b widths C)
    (bound : R.S.blocks.a ≤ aCap)
    (use : measuredDelays c A cube j₀ visible η δ b widths C fun S Z Y trial =>
      R.Retained S Z Y trial ∧ P S Z Y trial) :
    onMeasuredBank keep aCap c A cube j₀ visible η δ b widths C P := by
  cases keep
  · intro d D hd hD
    obtain ⟨S, Z, Y, trial, h, h', _, actual⟩ := use d D hd hD
    exact ⟨S, Z, Y, trial, h, h', actual⟩
  · exact ⟨R, bound, use⟩

private theorem onMeasuredBank_mono
    (sel : onMeasuredBank keep aCap c A cube j₀ visible η δ b widths C P)
    (imp : ∀ S Z Y trial, P S Z Y trial → Q S Z Y trial) :
    onMeasuredBank keep aCap c A cube j₀ visible η δ b widths C Q := by
  cases keep
  · intro d D hd hD
    obtain ⟨S, Z, Y, trial, h, h', actual⟩ := sel d D hd hD
    exact ⟨S, Z, Y, trial, h, h', imp S Z Y trial actual⟩
  · obtain ⟨R, bound, use⟩ := sel
    refine ⟨R, bound, ?_⟩
    intro d D hd hD
    obtain ⟨S, Z, Y, trial, h, h', same, actual⟩ := use d D hd hD
    exact ⟨S, Z, Y, trial, h, h', same, imp S Z Y trial actual⟩

end QG.Scalar.Integration.Marked
