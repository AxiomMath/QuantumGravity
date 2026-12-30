import QG.Scalar.Dynamics.Einstein.Transport.OrbitBankAgreement
import QG.Scalar.Dynamics.Einstein.Transport.OrbitDelayLower

/-! Carry the physical trial and both rounded decisions through a change of delays. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Canonical Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

/-- The same fitted bank and lower clock work after the two delay lists
are specified. Only the later upper insertion uses those lists. -/
theorem exists_orbit_delayed_trial {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {w : ℕ → ℝ} {C : ℝ} (trial : ChosenTrial S.fit completedSectors b w C)
    (lower : Canonical.LowerClock.Data S.core.fullSignedPackets A
      (trialPhysicalLogCutoff c) canonicalActiveBands (c.mass * S.mesh.B))
    (hLower : OrbitDelayLower S lower) (hh : S.mesh.B < S.design.windows.high)
    {α : ℝ} (hFit : PhysicalFittedMatch S.fit α) (hCount : FittedCountBound S.fit)
    (hAction : FittedFieldAction S.fit)
    (delay R : ℕ → ℝ) (hd : ∀ j : ℕ, delay j ∈ Ioc (0 : ℝ) ((2 : ℝ)^(-(j : ℝ))))
    (hR : ∀ j : ℕ, (2 : ℝ)^(4*j) ≤ R j) :
    ∃ (S' : RadialRegistration.Selection c A)
      (trial' : ChosenTrial S'.fit completedSectors b w C),
      S'.mesh = S.mesh ∧ S'.design.windows = S.design.windows ∧
      S'.design.d = delay ∧ S'.design.D = R ∧
      S'.blocks.trialPower = S.blocks.trialPower ∧
      S'.fit.region.carrierStart = S.fit.region.carrierStart ∧
      HEq S'.low lower ∧ S'.fit.flat = S.fit.flat ∧ S'.fit.map = S.fit.map ∧
      PhysicalFittedMatch S'.fit α ∧ FittedCountBound S'.fit ∧ FittedFieldAction S'.fit ∧
      HEq trial'.stages trial.stages ∧ OrbitBankAgreement S trial S' trial' ∧
      (HighTrialAngular S'.design trial'.stages ↔ HighTrialAngular S.design trial.stages) := by
  let design : Design c S.mesh :=
    { S.design with d := delay, D := R, d_bounds := hd, D_bounds := hR }
  let V := physicalReserveData S.core.fullSignedRealization S.blocks
    (trialPhysicalLogCutoff c) S.reserve
  let fit : UpperClock.Fit design V :=
    ⟨S.fit.region, S.fit.X, S.fit.projection, S.fit.union, S.fit.excludes, S.fit.reserve,
      S.fit.flat, S.fit.spatial, S.fit.outside, S.fit.reduces, S.fit.map, S.fit.realMap,
      S.fit.support, S.fit.matching, S.fit.ends⟩
  have hMatch : PhysicalFittedMatch fit α :=
    ⟨⟨hFit.count, hFit.transport, hFit.inactive, hFit.energy⟩, hFit.carrier, hFit.polar⟩
  let S' : RadialRegistration.Selection c A :=
    { S with
      design := design
      low := lower
      fit := fit
      bounds := by
        intro U hU
        apply hLower U hh
        · rw [hU]
          exact hMatch.toFittedClassMatch
        · rw [hU]
          exact hCount }
  let T := trial.trial
  let trial' : ChosenTrial S'.fit completedSectors b w C :=
    { stages := trial.stages
      bounds := trial.bounds
      trial := ⟨T.firstCoefficient, T.secondCoefficient, T.rows, T.joint, T.rowJoint,
        T.exhausts, T.decisions, T.energySupport, T.firstChoice, T.secondBudget, T.secondEnergy,
        T.rawAtoms, T.spatial, T.reducesActive, T.outside, T.activeEvent⟩
      resolution := trial.resolution
      controls := trial.controls
      saturation := trial.saturation
      positive := trial.positive
      unbounded := trial.unbounded
      width := trial.width
      cost := trial.cost
      margin := trial.margin
      band := trial.band
      curves := trial.curves }
  exact ⟨S', trial', rfl, rfl, rfl, rfl, rfl, rfl, HEq.rfl, rfl, rfl, hMatch, hCount, hAction,
    HEq.rfl, ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩, Iff.rfl⟩

end QG.Scalar.Dynamics.Einstein
