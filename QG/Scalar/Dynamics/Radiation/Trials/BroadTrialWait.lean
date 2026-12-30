import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialMotion
import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialMargin
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadFromResponse
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadArcZeroGradient
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadArcQuarter
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadArcFirst
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadTrialPathMargin
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadArcZeroResponse

/-! The sharp signed wait on a single chosen physical arc. -/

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
open Canonical.BH.RegularFlow (coordinates)

/-- The signed path and its own fluctuation tangent. The response is
needed only for a nonzero first amplitude. -/
structure BroadTrialWait (δ : ℝ) (e : Canonical.Background (base c)) (L b : ℕ → ℝ)
    (x : ℕ → Amp) (u : Amp) (t : ℝ) (B : ℕ → Finset ℕ)
    (y g : ℕ → ℝ → Amp) : Prop where
  path : BroadTrialArc S trial L b x B y g t
  tangent : BroadTrialTangent S trial L B y t
  infrared : ∃ K ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) t,
      normAmp (weightAmp broadQuarterWeight ((-Complex.I) • toAmp c (g n s))) ≤
        K * (broadShareCost S.design.windows δ S.blocks.a L b n * (b n)^2)
  response : ¬ u =ᵐ[volume] 0 →
    Tendsto (fun n =>
      coordinates 0 (toEnergy c (((b n)^2)⁻¹ • (toAmp c (y n t) - freeFlight t (x n)))) -
      (1 - broadShare S.design.windows δ S.blocks.a (L n) (b n)) •
        (responseFlightSource e u t - responseDriftPart c (L n) u t)) atTop (𝓝 0)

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

/-- The incident edge and the rotated first profile give the margin
for the signed motion at every date, with the tangent of this path. -/
theorem broad_trial_matched_motion (ha : S.blocks.a ≤ 1) (hslow : ∀ᶠ j in atTop, bits j ≤ j)
    (hs : SmallSignal L b) (hδ : 0 < δ)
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
    (hFirst : ∀ m, ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) t,
      xNorm m (toEnergy c (freeFlight (t-s) (toAmp c (y n s))) -
        b n • freeFlight t (toEnergy c u)) ≤
        C * (broadShareCost S.design.windows δ S.blocks.a L b n * (b n)^2)) :
    BroadMotion (D.final F p ops) completedSectors L (broadFrameLabel c L x)
      (broadFrameLabel c L (fun n => toAmp c (y n t)))
      (fun n => pulseRadialWait (D.factors F p ops) (L n*t)) := by
  obtain ⟨U₁,Q,h,_⟩ := id tangent
  have hGap : ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, ‖L n • flux (y n q)‖ + 2*(L n)^(9/10:ℝ) ≤
      L n*xNorm 0 (y n q)^2 + L n *
        (∑ i ∈ B n, newtonSignedValue S.design trial.stages (toAmp c (y n q)) (L n) i) := by
    by_cases hu : u =ᵐ[volume] 0
    · exact broad_trial_arc_margin S trial windows hRate hW hG ha hslow hs hx.entry hFloor
        hLive hStrict arc h (hEdge hu)
    exact broad_trial_path_margin S trial windows hRate hW hG hs hδ hx.linear hu
      hFloor hLive arc hFirst
  exact broad_trial_motion S trial D F p o bnd hU hr hs hFloor hLive
    arc tangent hGap

set_option maxHeartbeats 3200000 in
/-- A nonzero first profile gives a uniform relative margin. A null
one uses the incident edge and conservation on the same arc, and
has zero response. -/
theorem broad_trial_wait (ha : S.blocks.a ≤ 1) (hslow : ∀ᶠ j in atTop, bits j ≤ j)
    (hs : SmallSignal L b) (hδ : 0 < δ)
    (hx : BroadShareExpansion c S.design.windows δ S.blocks.a L b x u v)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hStrict : ∀ᶠ n in atTop, let y := toEnergy c (x n)
      L n^(95/100:ℝ) < L n*xNorm 0 y^2 - ‖L n • flux y‖)
    (hEdge : u =ᵐ[volume] 0 → BroadTrialEdge S trial L x)
    (wait : BroadTrialWait S trial δ D.e L b x u t B y g) :
    BroadActiveWait D.e (lateShear c) S.design.windows δ S.blocks.a (D.factors F p ops)
      completedSectors L b (fun _ => True) x u t := by
  obtain ⟨U₁,Q,h,_⟩ := wait.tangent
  obtain ⟨hF,hStart,hEnd,hAt,hDeriv,hB⟩ :=
    broad_arc_dynamics S trial hs hG hFloor hLive wait.path h
  have hFirst := broad_arc_first (broad_share_cost S.design.windows δ S.blocks.a L b)
    hStart hx.first hF hDeriv hB
  have motion := broad_trial_matched_motion S trial D F p o bnd hU hr windows hRate hW hG
    ha hslow hs hδ hx hFloor hLive hStrict hEdge wait.path wait.tangent hFirst
  have hir := broad_arc_quarter S trial hs hG hFloor hLive wait.path h wait.infrared
  obtain ⟨hStep,hInverse,hEnergy⟩ :=
    broad_arc_bounds S trial hs hG hFloor hLive wait.path h hx.entry hir
  refine broad_active_from_response (T := t) (Y := D.final F p ops) (e := D.e)
    (x := x) (y := fun n => toAmp c (y n t)) (u := u) (W := S.design.windows)
    (δ := δ) (a := S.blocks.a) (S := completedSectors) (f := D.factors F p ops)
    (wait.path.entry (fun _ => t)) motion hStep hInverse hEnergy ?_
  by_cases hu : u =ᵐ[volume] 0
  · have hSmall := broad_arc_zero_gradient S trial hG (T := t) (y := y)
      (g := fun n s => (-Complex.I) • toAmp c (g n s)) hs hδ hu hFirst hAt
    exact broad_arc_zero_response (Y := base c) D.e
      (W := S.design.windows) (T := t) (z := fun n => toAmp c (y n t) - freeFlight t (x n))
      (F := fun n s => freeFlight (t-s) (toAmp c (y n s)))
      (v := fun n s => freeFlight (t-s) ((-1/c.hbar) • g n s))
      (G := fun n s => freeFlight (t-s) ((-Complex.I) • toAmp c (g n s)))
      hs hδ S.blocks.a_pos hx.linear hu hF hEnd hDeriv hSmall
  exact wait.response hu

end QG.Scalar.Dynamics.Radiation
