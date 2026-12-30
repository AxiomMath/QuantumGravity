import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialTrace
import QG.Scalar.Dynamics.Radiation.Trials.BroadForward
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadGapActive
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadTrialTransfer

/-! Reach every exit using only the leading comparison of a high radial wait. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Einstein

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open QG.Approximation
open QG.Scalar.Integration.RegisteredNearby (PhysicalWord)

variable {c : Constants} {B : CollisionData} (S : RadialRegistration.Selection c B)
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → NewtonLocalGroup c}

variable {s : Schedule} {first : ℕ} {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first d d' shell)
    {P : (ℕ → ℝ) → (ℕ → Amp) → Prop}

/-- The detector floor precedes the upper comparison, the word and every
probe or closing list. The same predicate works on all surviving sublists. -/
theorem broad_trial_prices (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {B : CollisionData} (S : RadialRegistration.Selection c B)
      {η δ : ℝ} {Z : Choice c C 25 η j₀ S.design.windows}
      {visible : ℕ} (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a),
      0 < δ → TrialOnsets S.design.windows →
      ∀ {F : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z F →
      (∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l) →
      ∃ P, BroadTrialReach S Z δ P ∧
        ∀ s : Schedule, ∃ floor : ℕ → ℝ, ∀ {space species : ℕ → ℝ} {first : ℕ}
          {shell : ℕ → Op completedHilbert} (Q : PhysicalWord S Y F s first space species shell),
          floor ≤ space → BroadReachedPrices Q P := by
  filter_upwards [broad_positioned c C] with j₀ position
  intro B S η δ Z visible Y hδ hW F rot pay
  obtain ⟨P,reach⟩ := broad_trial_reach S Y rot pay hδ
  refine ⟨P,reach,?_⟩
  intro s
  obtain ⟨floor,install⟩ := position S Y hδ hW rot s P reach.detection
  refine ⟨floor,?_⟩
  intro space species first shell Q hSpace
  obtain ⟨V,U,hV,hU,h⟩ := install Q hSpace
  exact broad_forward_prices Q reach.arcs hV hU h rot pay hδ hW

variable {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    {L b : ℕ → ℝ}

local notation "ops" => RadialRegistration.operating S.core o

set_option backward.isDefEq.respectTransparency false in
/-- Apply the strict cone comparison on the registered slab. The reached
exit follows from its leading motion, even though the positions were
chosen before the upper continuation frame. -/
theorem BroadTrialReach.gap (reach : BroadTrialReach S Z δ P)
    (h : BroadReachedPrices Q P) (rad : PhysicalRadialBounds S.low U) (hU : U.fit = S.fit)
    (hr : F.radial = RadialRegistration.factor S.core rad)
    (hδ : 0 < δ) (hW : TrialOnsets S.design.windows) (hs : SmallSignal L b)
    (far : BroadFarSteps S.design.windows δ S.blocks.a D.e (D.background F p ops)
      (D.factors F p ops) completedSectors L b (fun _ _ => True)) :
    BroadGapSteps S Z Q D.e (D.background F p ops) (D.factors F p ops) completedSectors L b := by
  have sig {φ : ℕ → ℕ} (hφ : StrictMono φ) : SmallSignal (L ∘ φ) (b ∘ φ) :=
    ⟨hs.1.comp hφ.tendsto_atTop,hs.2.comp hφ.tendsto_atTop⟩
  refine ⟨fun φ => P (L ∘ φ),reach.zero hs.1,?_,?_,?_,reach.pass hs,?_,?_,?_⟩
  · exact fun _ hp hψ => reach.arcs.comp hp hψ.tendsto_atTop
  · exact fun hφ hp hx hz => reach.impulse (sig hφ) hp hx hz
  · exact fun hφ hp hx => reach.flight (sig hφ).1 hp hx
  · refine broad_active_of_forward Q hδ hW hs (reach.pass hs) ?_
    intro φ x u v hφ hp hx hLarge j hm
    exact ⟨id,strictMono_id,h (sig hφ) hp hx.entry hLarge hm⟩
  · intro φ x u v hφ hp hx hg t ht
    obtain ⟨ψ,hψ,wait⟩ := far.1 hφ trivial hx hg t ht
    refine ⟨ψ,hψ,?_⟩
    intro z hz he r hw
    obtain ⟨y,_,hy,motion,price,limit⟩ := wait z hz he r hw
    have hs' := sig (hφ.comp hψ)
    have entry := hx.entry.subseq hψ.tendsto_atTop
    have transfer := broad_trial_transfer S D F p o rad hU hr hs' entry
      (hψ.tendsto_atTop.eventually (hg.mono fun _ hn => hn.2.1)) t motion.1
    have start := reach.arcs.comp (L := L ∘ φ) (φ := ψ) hp hψ.tendsto_atTop
    have reached := reach.wait (L := L ∘ φ ∘ ψ) (x := x ∘ ψ) (y := y) hs'.1 start t transfer
    exact ⟨y,reached,hy,motion,price,limit⟩
  intro φ hφ hClock u y v hclose hy hx he
  exact far.2 hφ hClock hclose ⟨trivial,hy.2⟩ hx he

end QG.Scalar.Dynamics.Radiation
