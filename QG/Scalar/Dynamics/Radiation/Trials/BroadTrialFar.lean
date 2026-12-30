import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialWait
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadTrialReturn
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadGapActive
import QG.Scalar.Fields.Returns.Laws.ClosingReturnWave

/-! The strict-gap comparison at the installed field and background. -/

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
open Canonical.RadialDelay (Windows)

/-- The strict complement of the free and small angular-defect cuts. -/
def BroadTrialRange (c : Constants) (W : Windows) (L : ℕ → ℝ) (x : ℕ → Amp) : Prop :=
  ∀ᶠ n in atTop, let y := toEnergy c (x n)
    let e := xNorm 0 y^2
    (broadShareStage W (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e ∧
      L n^(95/100:ℝ) < L n*e - ‖L n • flux y‖

/-- Both the signed waits and the closing observation use the same
incident test on null first profiles. -/
structure BroadTrialInputs (δ : ℝ) (e₀ : Canonical.Background (base c))
    (L b : ℕ → ℝ) : Prop where
  wait : ∀ {φ x u v}, StrictMono φ →
    BroadShareExpansion c S.design.windows δ S.blocks.a (L ∘ φ) (b ∘ φ) x u v →
    BroadTrialRange c S.design.windows (L ∘ φ) x →
    ∀ t : ℝ, t ≠ 0 → ∀ B : ℕ → Finset ℕ,
    (∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L (φ n)*xNorm 0 (toEnergy c (x n))^2) (B n)) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ y g,
      BroadTrialWait S trial δ e₀ (L ∘ φ ∘ ψ) (b ∘ φ ∘ ψ) (x ∘ ψ) u t (B ∘ ψ) y g
  edge : ∀ {φ x u v}, StrictMono φ →
    BroadShareExpansion c S.design.windows δ S.blocks.a (L ∘ φ) (b ∘ φ) x u v →
    BroadTrialRange c S.design.windows (L ∘ φ) x →
    u =ᵐ[volume] 0 → BroadTrialEdge S trial (L ∘ φ) x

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
    {L b : ℕ → ℝ} {δ : ℝ}

local notation "ops" => RadialRegistration.operating S.core o

include hU hr windows hRate hW hG

set_option backward.isDefEq.respectTransparency false in
/-- Apply the selected signed comparison and raw time insertion at the
same registered factors. Each wait may pass to its own subsequence. -/
theorem broad_trial_far (ha : S.blocks.a ≤ 1) (hslow : ∀ᶠ j in atTop, bits j ≤ j)
    (hs : SmallSignal L b) (hδ : 0 < δ)
    (inputs : BroadTrialInputs S trial δ D.e L b) :
    BroadFarSteps S.design.windows δ S.blocks.a D.e (D.background F p ops)
      (D.factors F p ops) completedSectors L b (fun _ _ => True) := by
  have sig {φ : ℕ → ℕ} (hφ : StrictMono φ) : SmallSignal (L ∘ φ) (b ∘ φ) :=
    ⟨hs.1.comp hφ.tendsto_atTop,hs.2.comp hφ.tendsto_atTop⟩
  constructor
  · intro φ x u v hφ _ hx hRange t ht
    have hFloor := hRange.mono fun _ hn => And.intro hn.1 hn.2.1
    obtain ⟨B,hLive⟩ := broad_trial_bank S trial (x := x) (sig hφ).1 hFloor
    obtain ⟨ψ,hψ,y,g,wait⟩ := inputs.wait hφ hx hRange t ht B hLive
    have hRange' : BroadTrialRange c S.design.windows (L ∘ φ ∘ ψ) (x ∘ ψ) :=
      hψ.tendsto_atTop.eventually hRange
    have jet := hx.subseq hψ.tendsto_atTop
    exact ⟨ψ,hψ,broad_trial_wait S trial D F p o bnd hU hr windows hRate hW hG
      ha hslow (sig (hφ.comp hψ)) hδ jet (hψ.tendsto_atTop.eventually hFloor)
      (hψ.tendsto_atTop.eventually hLive) (hRange'.mono fun _ hn => hn.2.2)
      (inputs.edge (hφ.comp hψ) jet hRange') wait⟩
  · intro φ hφ _ s x v hclose hRange hx hFit z
    have h := hRange.2.2
    obtain ⟨r,hw⟩ := returnWave_of_closing (D.background F p ops) s hclose
    obtain ⟨g,hRay,hPrice,hTime⟩ :=
      broad_trial_return S trial D F p o bnd hU hr windows hRate hW hG ha hslow
        (sig hφ) hx.entry (h.mono fun _ hn => ⟨hn.1,hn.2.1⟩)
        (h.mono fun _ hn => hn.2.2) hw hFit (fun _ => inputs.edge hφ hx h EventuallyEq.rfl)
    exact ⟨g,broadTrialEnergy S trial,hRay,hPrice,hTime⟩

end QG.Scalar.Dynamics.Radiation
