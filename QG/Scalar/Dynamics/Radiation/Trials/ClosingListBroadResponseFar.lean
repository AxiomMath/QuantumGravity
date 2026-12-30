import QG.Scalar.Fields.Newton.Angular.HighConeTrial
import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialFar
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadClockFloor
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadResponseRestrict

/-! The signed response supplies the far waits and the cone estimate supplies the return edge. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open Witness QG.Approximation Canonical Einstein
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)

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
    {L b : ℕ → ℝ} {δ : ℝ}

local notation "ops" => RadialRegistration.operating S.core o

include hU hr windows hRate hW hG

set_option backward.isDefEq.respectTransparency false in
theorem broad_response_far (ha : S.blocks.a ≤ 1) (hslow : ∀ᶠ j in atTop, bits j ≤ j)
    (hcap : S.blocks.a ≤ highConeCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hs : SmallSignal L b)
    (hClock : ∃ ε > (0:ℝ), ∀ᶠ n in atTop,
      ε ≤ (b n)^2 * (1+(S.design.windows.stage ((L n)^5):ℝ)))
    (wait : ∀ {l d : ℕ → ℝ} {x : ℕ → Amp} {u : Amp} {v : ℕ → Amp},
      SmallSignal l d → (∃ ε > (0:ℝ), ∀ᶠ n in atTop, ε ≤ (d n)^2*broadShareStage S.design.windows (l n)) →
      ResponseShareJet c S.design.windows δ S.blocks.a l d x u v →
      BroadTrialRange c S.design.windows l x → ∀ t : ℝ, t ≠ 0 → ∀ B : ℕ → Finset ℕ,
        (∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
          (l n*xNorm 0 (toEnergy c (x n))^2) (B n)) →
        BroadActiveWait D.e (lateShear c) S.design.windows δ S.blocks.a (D.factors F p ops)
          completedSectors l d (fun _ => True) x u t) :
    BroadFarSteps S.design.windows δ S.blocks.a D.e (D.background F p ops)
      (D.factors F p ops) completedSectors L b (fun _ _ => True) := by
  have hSignal {φ : ℕ → ℕ} (hφ : StrictMono φ) : SmallSignal (L ∘ φ) (b ∘ φ) :=
    ⟨hs.1.comp hφ.tendsto_atTop, hs.2.comp hφ.tendsto_atTop⟩
  obtain ⟨ε, hε, hClock⟩ := hClock
  have hStage : ∀ᶠ n in atTop, ε / 2 ≤ (b n)^2 * broadShareStage S.design.windows (L n) := by
    filter_upwards [hClock, hs.1.eventually (broad_clock_stage hW)] with n hn hCompare
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    calc
      ε ≤ (b n)^2 * (1 + (S.design.windows.stage ((L n)^5) : ℝ)) := hn
      _ ≤ (b n)^2 * (2 * broadShareStage S.design.windows (L n)) :=
        mul_le_mul_of_nonneg_left hCompare (sq_nonneg _)
      _ = _ := by ring
  constructor
  · intro φ x u v hφ _ hx hRange t ht
    have hFloor := hRange.mono fun _ hn => And.intro hn.1 hn.2.1
    obtain ⟨B, hLive⟩ := broad_trial_bank S trial (x := x) (hSignal hφ).1 hFloor
    refine ⟨id, strictMono_id, ?_⟩
    exact wait (hSignal hφ) ⟨ε / 2, half_pos hε, hφ.tendsto_atTop.eventually hStage⟩
      hx.response_jet hRange t ht B hLive
  · intro φ hφ _ s x v hClose hRange hx hFit z
    have hStrict := hRange.2.2
    obtain ⟨r, hWave⟩ := returnWave_of_closing (D.background F p ops) s hClose
    have hEdge := high_cone_trial c S trial hcap hWide (hSignal hφ) hx.entry
    obtain ⟨g, hRay, hPrice, hTime⟩ :=
      broad_trial_return S trial D F p o bnd hU hr windows hRate hW hG ha hslow
        (hSignal hφ) hx.entry (hStrict.mono fun _ hn => ⟨hn.1, hn.2.1⟩)
        (hStrict.mono fun _ hn => hn.2.2) hWave hFit (fun _ => hEdge)
    exact ⟨g, broadTrialEnergy S trial, hRay, hPrice, hTime⟩

end QG.Scalar.Dynamics.Radiation
