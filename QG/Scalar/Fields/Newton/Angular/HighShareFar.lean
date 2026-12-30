import QG.Scalar.Fields.Newton.Angular.HighShareWait
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadResponseFar

/-! Physical witnesses for the signed far wait. The reached response
may use the actual solved exit before the next turn. The annular
application includes the closing time observation. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Dynamics.Radiation QG.Scalar.Dynamics.Einstein
open Witness QG.Approximation Canonical QG.Spectral
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {U : UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    (bnd : PhysicalRadialBounds S.low U) (hU : U.fit = S.fit)
    (hr : F.radial = RadialRegistration.factor S.core bnd)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|)
    (hW : TrialOnsets S.design.windows)
    (hPay : ∀ᶠ j in atTop, broadThinCost bits ℓ j ≤ |rate j|)
    (hCap : S.blocks.a ≤ broadThinCap c)
    (hSlow : ∀ᶠ j in atTop, bits j ≤ j)

local notation "ops" => RadialRegistration.operating S.core o

include hU hr ha hWide hAngular windows hRate hW hPay hCap hSlow

/-- The endpoint is supplied on the given incident bank for every
signed duration. The general weighted response and the annular
radiation wait have one physical realization. -/
theorem high_selected_wait {L b : ℕ → ℝ} {x : ℕ → Amp} {u : Amp} {v : ℕ → Amp}
    {δ : ℝ} (hs : SmallSignal L b) (hδ : 0 < δ)
    (hx : ResponseShareJet c S.design.windows δ S.blocks.a L b x u v)
    (hRange : BroadTrialRange c S.design.windows L x) (t : ℝ)
    {B : ℕ → Finset ℕ} (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n)) :
    ∃ (y z : ℕ → ℝ → Amp) (grad : ℕ → Amp → Amp),
      (∀ n s, Amplitude (toAmp c (z n s)) ∧
        ∀ m, Amplitude (weightAmp (labelWeight m) (toAmp c (z n s)))) ∧
      (∀ᶠ n in atTop, ∃ hl : 0 < L n,
        HighSolvedArc S trial hl (B n) (x n) |t| (y n) (z n) (grad n)) ∧
      ResponseHighWait (X := base c) D.e S.design.windows δ S.blocks.a (D.factors F p ops)
        completedSectors L b (fun w => w = fun n => toAmp c (z n t)) x u t ∧
      BroadActiveWait D.e (lateShear c) S.design.windows δ S.blocks.a (D.factors F p ops)
        completedSectors L b (fun w => w = fun n => toAmp c (z n t)) x u t := by
  have hFloor := hRange.mono fun _ hn => And.intro hn.1 hn.2.1
  obtain ⟨y,z,grad,hValid,hArc⟩ := high_selected_arcs S trial ha hWide hAngular hs.1
    (tendsto_nhds_of_tendsto_nhdsWithin hs.2) hx.entry hFloor hLive t
  exact ⟨y,z,grad,hValid,hArc,high_solved_wait S trial D F p o bnd hU hr ha hWide hAngular
    windows hRate hW hPay hCap hSlow hs hδ hx hRange hLive hValid hArc⟩

/-- The actual signed high steps and closing observation on all of Theorem 4's far
sequences. The fitted inputs are fixed before the sequence. -/
theorem high_selected_far {L b : ℕ → ℝ} {δ : ℝ} (hs : SmallSignal L b) (hδ : 0 < δ)
    (hClock : ∃ ε > (0:ℝ), ∀ᶠ n in atTop,
      ε ≤ (b n)^2 * (1+(S.design.windows.stage ((L n)^5):ℝ))) :
    BroadFarSteps S.design.windows δ S.blocks.a D.e (D.background F p ops)
      (D.factors F p ops) completedSectors L b (fun _ _ => True) := by
  have hG := high_selected_trial_estimate S trial ha hWide hAngular hW
  have haCone := ha.trans (high_flight_cap c).2
  refine broad_response_far S trial D F p o bnd hU hr windows hRate hW hG
    (haCone.trans (high_cone_cap c).2) hSlow haCone hWide hs hClock ?_
  intro l d x u v hSignal _ hx hRange t _ B hLive
  obtain ⟨_,_,_,_,_,_,wait⟩ := high_selected_wait S trial D F p o bnd hU hr ha hWide hAngular
    windows hRate hW hPay hCap hSlow hSignal hδ hx hRange t hLive
  intro label hAnn hLabel response hReturn
  obtain ⟨w,_,hWait⟩ := wait label hAnn hLabel response hReturn
  exact ⟨w,trivial,hWait⟩

end QG.Scalar.Fields
