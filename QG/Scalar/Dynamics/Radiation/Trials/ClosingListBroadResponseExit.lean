import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialWait

/-! The priced exit and active wait of the same signed solution. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open Witness QG.Approximation Canonical Einstein
open Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {U : UpperClock.Data S.design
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
    {δ : ℝ} {u : Amp}

local notation "ops" => RadialRegistration.operating S.core o

include hU hr windows hRate hW hG

theorem broad_response_exit (ha : S.blocks.a ≤ 1) (hslow : ∀ᶠ j in atTop, bits j ≤ j)
    (hs : SmallSignal L b) (hx : BroadEntry c L b x)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hStrict : ∀ᶠ n in atTop, let y := toEnergy c (x n)
      L n^(95/100:ℝ) < L n*xNorm 0 y^2 - ‖L n • flux y‖)
    (hEdge : BroadTrialEdge S trial L x)
    (arc : BroadTrialArc S trial L b x B y g t)
    (tangent : BroadTrialTangent S trial L B y t)
    (price : MiddleInput (fun n => broadShareCost S.design.windows δ S.blocks.a L b n * (b n)^2)
      (fun n => toAmp c (y n t) - freeFlight t (x n)))
    (response : Tendsto (fun n =>
      coordinates 0 (toEnergy c (((b n)^2)⁻¹ • (toAmp c (y n t) - freeFlight t (x n)))) -
        (1 - broadShare S.design.windows δ S.blocks.a (L n) (b n)) •
          (responseFlightSource (X := base c) D.e u t - responseDriftPart c (L n) u t)) atTop (𝓝 0)) :
    ResponseHighWait (X := base c) D.e S.design.windows δ S.blocks.a (D.factors F p ops)
      completedSectors L b (fun z => z = fun n => toAmp c (y n t)) x u t ∧
    BroadActiveWait D.e (lateShear c) S.design.windows δ S.blocks.a (D.factors F p ops)
      completedSectors L b (fun _ => True) x u t := by
  obtain ⟨U₁, Q, hExpansion, _⟩ := id tangent
  have hMargin := broad_trial_arc_margin S trial windows hRate hW hG ha hslow hs hx hFloor
    hLive hStrict arc hExpansion hEdge
  have hMotion := broad_trial_motion S trial D F p o bnd hU hr hs hFloor hLive arc tangent hMargin
  have hExit := arc.entry (fun _ => t)
  refine ⟨⟨fun n => toAmp c (y n t), rfl, hExit.intervals, hMotion.1, price, response⟩, ?_⟩
  obtain ⟨hF, _, hEnd, _, hDeriv, hBounds⟩ :=
    broad_arc_dynamics S trial hs hG hFloor hLive arc hExpansion
  have hb : ∀ᶠ n in atTop, b n ≠ 0 := hs.2.eventually self_mem_nhdsWithin
  obtain ⟨hAmp, hEnergy⟩ := broad_arc_normalized hb hF hEnd hDeriv hBounds
  exact broad_active_from_response hExit hMotion price hAmp hEnergy response

end QG.Scalar.Dynamics.Radiation
