import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialFar
import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialSoft
import QG.Scalar.Dynamics.Radiation.Trials.BroadFrameActive
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadResponseRestrict
import QG.Scalar.Dynamics.Radiation.Trials.BroadReached

/-! The signed radiation wait from the same priced radial response as the Einstein limit. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open Scattering.RadialRegistration (base before)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

open MeasureTheory

open Witness QG.Approximation Canonical Einstein
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)

variable {U : UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    (bnd : PhysicalRadialBounds S.low U) (hU : U.fit = S.fit)
    (hr : F.radial = RadialRegistration.factor S.core bnd)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|)
    (hW : TrialOnsets S.design.windows)
    (hG : BroadTrialEstimate S trial)
    {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    {y g : ℕ → ℝ → Amp} {t : ℝ}
    {δ : ℝ} {u : Amp} {v : ℕ → Amp}

local notation "ops" => RadialRegistration.operating S.core o

include hU hr windows hRate hW hG

set_option backward.isDefEq.respectTransparency false in
/-- The physical tangent supplies the vacuum comparison. A priced
response for any transfer of the same unitary gives the increment
and the first nontrivial coefficient on this signed path. -/
theorem broad_trial_shared_wait (ha : S.blocks.a ≤ 1) (hslow : ∀ᶠ j in atTop, bits j ≤ j)
    (hs : SmallSignal L b) (hb : subpower atTop L (fun n => |b n|⁻¹) 0) (hδ : 0 < δ)
    (hx : BroadShareExpansion c S.design.windows δ S.blocks.a L b x u v)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hStrict : ∀ᶠ n in atTop, let y := toEnergy c (x n)
      L n^(95/100:ℝ) < L n*xNorm 0 y^2 - ‖L n • flux y‖)
    (hEdge : u =ᵐ[volume] 0 → BroadTrialEdge S trial L x)
    (arc : BroadTrialArc S trial L b x B y g t)
    (tangent : BroadTrialTangent S trial L B y t)
    {P : (ℕ → Amp) → Prop}
    (response : ResponseHighWait (X := base c) D.e S.design.windows δ S.blocks.a
      (D.factors F p ops) completedSectors L b P x u t) :
    BroadActiveWait D.e (lateShear c) S.design.windows δ S.blocks.a (D.factors F p ops)
      completedSectors L b (fun _ => True) x u t := by
  obtain ⟨U₁,Q,h,_⟩ := id tangent
  obtain ⟨hF,hStart,hEnd,_,hDeriv,hB⟩ :=
    broad_arc_dynamics S trial hs hG hFloor hLive arc h
  have hFirst := broad_arc_first (broad_share_cost S.design.windows δ S.blocks.a L b)
    hStart hx.first hF hDeriv hB
  have motion := broad_trial_matched_motion S trial D F p o bnd hU hr windows hRate hW hG
    ha hslow hs hδ hx hFloor hLive hStrict hEdge arc tangent hFirst
  have hne : ∀ᶠ n in atTop, b n ≠ 0 := hs.2.eventually self_mem_nhdsWithin
  obtain ⟨hInv,hEnergy⟩ := broad_arc_normalized hne hF hEnd hDeriv hB
  have hLow := broad_trial_soft S trial windows hRate hW hG hs hx.entry hFloor hLive arc h
  exact broad_frame_active D F p ops hs hb hδ S.blocks.a_pos hx (arc.entry (fun _ => t))
    motion hLow hInv hEnergy response

end QG.Scalar.Dynamics.Radiation
