import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialObservation
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadTrialReturnMargin
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadTrialEdge

/-! The fitted return supplies the installed time insertion from the
incident flux gap and the first-edge condition on a null return. -/

noncomputable section

open Filter Set MeasureTheory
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
    {L b : ℕ → ℝ} {x : ℕ → Amp}

local notation "ops" => RadialRegistration.operating S.core o

include hU hr windows hRate hW hG

/-- Choose a live list and obtain its trial margin from the appropriate
estimate for the given fitted return. -/
theorem broad_trial_return (ha : S.blocks.a ≤ 1)
    (hslow : ∀ᶠ j in atTop, bits j ≤ j) {Y : Realized c} {e : Canonical.Background Y}
    {s : History} {r : Amp} (hs : SmallSignal L b) (hx : BroadEntry c L b x)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hGap : ∀ᶠ n in atTop, let y := toEnergy c (x n)
      L n^(95/100:ℝ) < L n*xNorm 0 y^2 - ‖L n • flux y‖)
    (hw : Canonical.ReturnWave e s r)
    (hFit : FittedReturn e s b (fun n => toEnergy c (x n)))
    (hEdge : r =ᵐ[volume] 0 → BroadTrialEdge S trial L x) :
    let z := fun n => toEnergy c (x n)
    ∃ g : ℕ → ℝ → Amp,
      (∀ᶠ n in atTop, broadTrialEnergy S trial (L n) 0 = 0 ∧ ∀ t ∈ Icc (0:ℝ) 1,
        HasDerivAt (fun u : ℝ => broadTrialEnergy S trial (L n) (u • z n))
          (2*(pairAmp (g n t) (z n)).re) t) ∧
      (∀ j : ℕ, ∃ K ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) 1,
        ScalarModel.X j (g n t - t • z n) ∧ xNorm j (g n t - t • z n) ≤ K * |b n|^4) ∧
      BroadTimeSteps (D.factors F p ops) completedSectors L b z (fun n => g n 1)
        (fun n => broadTrialEnergy S trial (L n) (z n)) := by
  obtain ⟨B, hLive⟩ := broad_trial_bank S trial hs.1 hFloor
  apply broad_trial_observation S trial D F p o bnd hU hr windows hRate hW hG
    hs hx hFloor hLive ?_ hw hFit
  by_cases hNull : r =ᵐ[volume] 0
  · exact broad_trial_edge S trial hW ha hslow hs hx hFloor hLive hGap (hEdge hNull)
  · exact broad_trial_return_margin S trial windows hRate hW hG hs hx hFloor hLive hw hFit hNull

end QG.Scalar.Dynamics.Radiation
