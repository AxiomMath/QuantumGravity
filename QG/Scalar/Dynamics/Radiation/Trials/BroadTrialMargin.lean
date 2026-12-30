import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialConservation
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadTrialGapTransfer
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadTrialEdge

/-! The first-edge test at the incident centre pays the full signed path. -/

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

open QG.Scalar.Integration.RegisteredContinuation (WindowTests)

variable {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|)
    (hW : TrialOnsets S.design.windows)
    (hG : BroadTrialEstimate S trial)
    {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    {y g : ℕ → ℝ → Amp} {t : ℝ}
    {U₁ Q : ℕ → ℝ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))}

include windows hRate hW hG

/-- Both signs and every date use the incident list. The margin follows
from the first edge at that one centre and the conserved quantities. -/
theorem broad_trial_arc_margin (ha : S.blocks.a ≤ 1) (hslow : ∀ᶠ j in atTop, bits j ≤ j)
    (hs : SmallSignal L b) (hx : BroadEntry c L b x)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hGap : ∀ᶠ n in atTop, let y := toEnergy c (x n)
      L n^(95/100:ℝ) < L n*xNorm 0 y^2 - ‖L n • flux y‖)
    (arc : BroadTrialArc S trial L b x B y g t)
    (h : HighExpansion c (uIcc 0 t) L y
        (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i)
        (fun n f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) U₁ Q)
    (hEdge : BroadTrialEdge S trial L x) :
    ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, ‖L n • flux (y n q)‖ + 2*(L n)^(9/10:ℝ) ≤
      L n*xNorm 0 (y n q)^2 + L n *
        (∑ i ∈ B n, newtonSignedValue S.design trial.stages (toAmp c (y n q)) (L n) i) := by
  exact broad_trial_gap_transfer S trial hs hFloor hLive arc
    (broad_trial_conserved S trial windows hRate hW hG hs hFloor hLive arc h)
    (broad_trial_edge S trial hW ha hslow hs hx hFloor hLive hGap hEdge)

end QG.Scalar.Dynamics.Radiation
