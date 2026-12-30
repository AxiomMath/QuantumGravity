import QG.Scalar.Fields.Newton.Evolution.HighSolvedEntry
import QG.Scalar.Fields.Newton.Evolution.HighSolvedTangent
import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialSharedFar

/-! The selected signed path, fluctuation and incident test for the
common far wait. The evolution works on the entire shrinking family. -/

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

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|)
    (hW : TrialOnsets S.design.windows)
    (hPay : ∀ᶠ j in atTop, broadThinCost bits ℓ j ≤ |rate j|)
    (hCap : S.blocks.a ≤ broadThinCap c)

include ha hWide hAngular windows hRate hW hPay hCap

/-- The physical solution, at both signs of t, supplies the path
and tangent required for the radiation comparison. -/
theorem high_solved_broad {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ} {t : ℝ}
    {y z : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp}
    (hs : SmallSignal L b) (hx : BroadEntry c L b x)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hValid : ∀ n s, Amplitude (toAmp c (z n s)) ∧
        ∀ m, Amplitude (weightAmp (labelWeight m) (toAmp c (z n s))))
    (hArc : ∀ᶠ n in atTop, ∃ hl : 0 < L n,
      HighSolvedArc S trial hl (B n) (x n) |t| (y n) (z n) (grad n)) :
    BroadTrialArc S trial L b x B z
      (fun n s => newtonSignedLabel c (grad n (z n s) - z n s)) t ∧
    BroadTrialTangent S trial L B z t :=
  high_solved_tangent S trial ha hWide hAngular windows hRate hW hs.1
    (tendsto_nhds_of_tendsto_nhdsWithin hs.2) hx hFloor hLive hArc
    (high_solved_entry S trial ha hWide hAngular windows hPay hCap hs hx (abs_nonneg t)
      (hFloor.mono fun _ hn => hn.2) hLive hValid hArc)

/-- This discharges both physical inputs of the shared trial test,
including the first-edge test when the incident profile vanishes. -/
theorem high_selected_dynamics {L b : ℕ → ℝ} (hs : SmallSignal L b) (δ : ℝ) :
    BroadTrialDynamics S trial δ L b := by
  have sig {φ : ℕ → ℕ} (hφ : StrictMono φ) : SmallSignal (L ∘ φ) (b ∘ φ) :=
    ⟨hs.1.comp hφ.tendsto_atTop,hs.2.comp hφ.tendsto_atTop⟩
  constructor
  · intro φ x u v hφ hx hRange t _ B hLive
    have hFloor := hRange.mono fun _ hn => And.intro hn.1 hn.2.1
    have hb := tendsto_nhds_of_tendsto_nhdsWithin (sig hφ).2
    obtain ⟨y,z,g,hValid,hArc⟩ := high_selected_arcs S trial ha hWide hAngular
      (sig hφ).1 hb hx.entry hFloor hLive t
    exact ⟨id,strictMono_id,z,_,high_solved_broad S trial ha hWide hAngular windows hRate hW
      hPay hCap (sig hφ) hx.entry hFloor hLive hValid hArc⟩
  · intro φ x u v hφ hx _ _
    exact high_cone_trial c S trial (ha.trans (high_flight_cap c).2) hWide (sig hφ) hx.entry

end QG.Scalar.Fields
