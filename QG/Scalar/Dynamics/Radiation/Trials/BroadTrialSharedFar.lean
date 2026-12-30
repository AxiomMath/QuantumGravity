import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialShared

/-! A common radial test before restricting the high response to either history. -/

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

/-- The signed path with its physical tangent and the test at the
incident centre. The price is supplied by the common response. -/
structure BroadTrialDynamics (δ : ℝ) (L b : ℕ → ℝ) : Prop where
  wait : ∀ {φ x u v}, StrictMono φ →
    BroadShareExpansion c S.design.windows δ S.blocks.a (L ∘ φ) (b ∘ φ) x u v →
    BroadTrialRange c S.design.windows (L ∘ φ) x →
    ∀ t : ℝ, t ≠ 0 → ∀ B : ℕ → Finset ℕ,
    (∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L (φ n)*xNorm 0 (toEnergy c (x n))^2) (B n)) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ y g,
      BroadTrialArc S trial (L ∘ φ ∘ ψ) (b ∘ φ ∘ ψ) (x ∘ ψ) (B ∘ ψ) y g t ∧
      BroadTrialTangent S trial (L ∘ φ ∘ ψ) (B ∘ ψ) y t
  edge : ∀ {φ x u v}, StrictMono φ →
    BroadShareExpansion c S.design.windows δ S.blocks.a (L ∘ φ) (b ∘ φ) x u v →
    BroadTrialRange c S.design.windows (L ∘ φ) x →
    u =ᵐ[volume] 0 → BroadTrialEdge S trial (L ∘ φ) x

open Witness Einstein

/-- For a reached input, keep a reached exit for subsequent letters of
the response. An annular first profile also gives a test for the signed
radiation path, whose own exit is selected independently. -/
def SharedResponseSteps {X : Realized c} (W : Windows) (δ a : ℝ)
    (e₀ : Canonical.Background (base c)) (f : Factors X) (T : Sectors X.H) (L b : ℕ → ℝ)
    (P : (ℕ → ℕ) → (ℕ → Amp) → Prop) : Prop :=
  ∀ {φ x u v}, StrictMono φ → P φ x ∨ Annular u →
    ResponseShareJet c W δ a (L ∘ φ) (b ∘ φ) x u v →
    BroadTrialRange c W (L ∘ φ) x →
    ∀ t : ℝ, t ≠ 0 → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ResponseHighWait e₀ W δ a f T (L ∘ φ ∘ ψ) (b ∘ φ ∘ ψ)
        (fun y => P φ x → P (φ ∘ ψ) y) (x ∘ ψ) u t

theorem SharedResponseSteps.reached {X : Realized c} {W : Windows} {δ a : ℝ}
    {e₀ : Canonical.Background (base c)} {f : Factors X} {T : Sectors X.H} {L b : ℕ → ℝ}
    {P : (ℕ → ℕ) → (ℕ → Amp) → Prop}
    (h : SharedResponseSteps W δ a e₀ f T L b P) :
    ResponseFarSteps W δ a e₀ f T L b P := by
  intro φ x u v hφ hp jet floor strict t ht
  have hRange : BroadTrialRange c W (L ∘ φ) x := by
    filter_upwards [floor,strict] with n hf hs
    exact ⟨hf.1,hf.2,hs⟩
  obtain ⟨ψ,hψ,y,hy,rest⟩ := h hφ (.inl hp) jet hRange t ht
  exact ⟨ψ,hψ,y,hy hp,rest⟩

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
/-- Retain the response subsequence, then choose the physical arc on
a further subsequence. Both use the same registered unitary. -/
theorem broad_trial_shared_far (ha : S.blocks.a ≤ 1) (hslow : ∀ᶠ j in atTop, bits j ≤ j)
    (hs : SmallSignal L b) (hb : subpower atTop L (fun n => |b n|⁻¹) 0) (hδ : 0 < δ)
    (inputs : BroadTrialDynamics S trial δ L b)
    {P : (ℕ → ℕ) → (ℕ → Amp) → Prop}
    (response : SharedResponseSteps S.design.windows δ S.blocks.a D.e
      (D.factors F p ops) completedSectors L b P) :
    BroadFarSteps S.design.windows δ S.blocks.a D.e (D.background F p ops)
      (D.factors F p ops) completedSectors L b (fun _ _ => True) := by
  have sig {φ : ℕ → ℕ} (hφ : StrictMono φ) : SmallSignal (L ∘ φ) (b ∘ φ) :=
    ⟨hs.1.comp hφ.tendsto_atTop,hs.2.comp hφ.tendsto_atTop⟩
  constructor
  · intro φ x u v hφ _ hx hRange t ht
    obtain ⟨ψ,hψ,wait⟩ := response hφ (.inr hx.linear) hx.response_jet hRange t ht
    have hRange' : BroadTrialRange c S.design.windows (L ∘ φ ∘ ψ) (x ∘ ψ) :=
      hψ.tendsto_atTop.eventually hRange
    have jet := hx.subseq hψ.tendsto_atTop
    have hFloor := hRange'.mono fun _ hn => And.intro hn.1 hn.2.1
    obtain ⟨B,hLive⟩ := broad_trial_bank S trial (x := x ∘ ψ) (sig (hφ.comp hψ)).1 hFloor
    obtain ⟨κ,hκ,y,g,arc,tangent⟩ := inputs.wait (hφ.comp hψ) jet hRange' t ht B hLive
    have hRange'' : BroadTrialRange c S.design.windows (L ∘ φ ∘ ψ ∘ κ) (x ∘ ψ ∘ κ) :=
      hκ.tendsto_atTop.eventually hRange'
    have jet' := jet.subseq hκ.tendsto_atTop
    have hsub := hφ.comp (hψ.comp hκ)
    have hb' : subpower atTop (L ∘ φ ∘ ψ ∘ κ) (fun n => |b (φ (ψ (κ n)))|⁻¹) 0 :=
      fun ε hε => hsub.tendsto_atTop.eventually (hb ε hε)
    have hResp := broad_response_restrict wait (sig (hφ.comp hψ)) hδ S.blocks.a_pos
      jet.entry hκ.tendsto_atTop
    exact ⟨ψ ∘ κ,hψ.comp hκ,broad_trial_shared_wait S trial D F p o bnd hU hr windows hRate hW hG
      ha hslow (sig hsub) hb' hδ jet' (hκ.tendsto_atTop.eventually hFloor)
      (hκ.tendsto_atTop.eventually hLive) (hRange''.mono fun _ hn => hn.2.2)
      (inputs.edge hsub jet' hRange'') arc tangent hResp⟩
  · intro φ hφ _ s x v hclose hRange hx hFit z
    have h := hRange.2.2
    obtain ⟨r,hw⟩ := returnWave_of_closing (D.background F p ops) s hclose
    obtain ⟨g,hRay,hPrice,hTime⟩ :=
      broad_trial_return S trial D F p o bnd hU hr windows hRate hW hG ha hslow
        (sig hφ) hx.entry (h.mono fun _ hn => ⟨hn.1,hn.2.1⟩)
        (h.mono fun _ hn => hn.2.2) hw hFit (fun _ => inputs.edge hφ hx h EventuallyEq.rfl)
    exact ⟨g,broadTrialEnergy S trial,hRay,hPrice,hTime⟩

end QG.Scalar.Dynamics.Radiation
