import QG.Scalar.Fields.Newton.Evolution.HighSolvedDynamics
import QG.Scalar.Fields.Newton.Activation.HighSelectedTrial

/-! The two laboratory comparisons on the same clamped exit. The
first input can be a general smooth weighted profile. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (lower_X xNorm_nonneg)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Dynamics.Radiation
open QG.Scalar.Dynamics.Einstein (MiddleInput)
open Witness QG.Approximation Canonical QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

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

/-- Physical motion on the full high range for either sign of the
wait. The exit is fixed by the trajectory. It has both comparison
precisions and the quadratic increment in every label weight. -/
theorem high_solved_motion {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ} {t : ℝ}
    {y z : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp}
    (hs : SmallSignal L b) (hx : BroadEntry c L b x)
    (hRange : BroadTrialRange c S.design.windows L x)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hValid : ∀ n s, Amplitude (toAmp c (z n s)) ∧
        ∀ m, Amplitude (weightAmp (labelWeight m) (toAmp c (z n s))))
    (hArc : ∀ᶠ n in atTop, ∃ hl : 0 < L n,
      HighSolvedArc S trial hl (B n) (x n) |t| (y n) (z n) (grad n)) :
    let w n := toAmp c (z n t)
    BroadEntry c L b w ∧
      BroadMotion (D.final F p ops) completedSectors L (broadFrameLabel c L x)
        (broadFrameLabel c L w) (fun n => pulseRadialWait (D.factors F p ops) (L n*t)) ∧
      MiddleInput (fun n => (b n)^2) (fun n => w n - freeFlight t (x n)) := by
  intro w
  have hFloor := hRange.mono fun _ hn => And.intro hn.1 hn.2.1
  have hGap := hRange.mono fun _ hn => hn.2.2
  obtain ⟨arc,tangent⟩ := high_solved_broad S trial ha hWide hAngular windows hRate hW
    hPay hCap hs hx hFloor hLive hValid hArc
  refine ⟨arc.entry (fun _ => t),?_,?_⟩
  · obtain ⟨_,_,h,_⟩ := id tangent
    have haCone := ha.trans (high_flight_cap c).2
    have hGrad := high_selected_trial_estimate S trial ha hWide hAngular hW
    have hEdge := high_cone_trial c S trial haCone hWide hs hx
    exact broad_trial_motion S trial D F p o bnd hU hr hs hFloor hLive arc tangent
      (broad_trial_arc_margin S trial windows hRate hW hGrad (haCone.trans (high_cone_cap c).2)
        hSlow hs hx hFloor hLive hGap arc h hEdge)
  · refine high_solved_increment S trial ha hWide hAngular hs hx.input (abs_nonneg t)
      (hFloor.mono fun _ hn => hn.2) hLive hValid hArc (s := fun _ => t) (q := fun _ => t) ?_
    filter_upwards [hArc] with n hn
    obtain ⟨_,h⟩ := hn
    exact ⟨(lt_add_one _).le,h.agree t le_rfl⟩

end QG.Scalar.Fields
