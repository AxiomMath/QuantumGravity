import QG.Scalar.Integration.Propagation.RegisteredWindowNewton
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckTrials

/-! The same two rounded decisions on the calibrated seven rays,
including the entire short segment at the selected slab. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredContinuation

open ScalarModel Boson Witness QG.Approximation Canonical Canonical.RadialDelay
open Fields (newtonSelectedRadial newtonOpeningBudget)
open Scattering

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- The positive mass condition holds at every moving centre on the
seven calibrated segments. Keep the shell bounds and the identification
of the joint fit for the signed generator comparison. -/
theorem PlanckCuts.trials {c : Constants} {A : CollisionData}
    {S : RadialRegistration.Selection c A} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ}
    (planck : PlanckCuts S (fun j => b j) ℓ C₀)
    (hC : 0 < C₀) (ha : S.blocks.a ≤ 1) (hb : Tendsto b atTop atTop)
    (hslow : ∀ᶠ j in atTop, b j ≤ j) (hℓ : Tendsto ℓ atTop atTop) :
  ∀ {U : UpperClock.Data S.design
    (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (B : PhysicalRadialBounds S.low U), U.fit = S.fit →
  ∀ {r₀ cap horizon : ℝ} (H : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    (F : FactorFamily (elementaryBoundary c)) (hF : F.radial = RadialRegistration.factor S.core B)
    {P : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws P m) (o : OperatingData completedHilbert),
  let R := newtonSelectedRadial S H F p o B hF
  let X := H.final F p (RadialRegistration.operating S.core o)
  R.upper.fit.flat = S.fit.flat ∧
  ∃ (W : EinsteinStages R.upper.fit.region (fun j => b j) ℓ C₀)
    (G : TrialShellBounds X.F.energy (W.rows R.d) (c.mass*R.V.blocks.a) (24*(c.mass/4800)/c.mass))
    (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := R.d) (V := R.V) R.upper.fit.region G),
    R.upper.fit.flat = T.joint ∧ W.controls ∧ W.b₀ = c.mass^3/230400 ∧
    newtonOpeningBudget c * Real.sqrt R.V.blocks.a ≤ min 1 W.b₀ ∧
    TrialPlanckBand R.d W completedSectors ∧ TrialPlanckTrials R.d W := by
  intro U B hU r₀ cap horizon H F hF P m p o R X
  obtain ⟨hflat, W, G, T, hT, hW, hb₀, hsmall, band⟩ := planck B hU H F hF p o
  exact ⟨hflat, W, G, T, hT, hW, hb₀, hsmall, band,
    trialPlanckTrials R.d W G hW hC ha hsmall hb hslow hℓ completedSectors rfl⟩

end QG.Scalar.Integration.RegisteredContinuation
