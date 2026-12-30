import QG.Scalar.Fields.Newton.Activation.HighSelectedEndpoints
import QG.Scalar.Dynamics.Radiation.ThinShells.BroadSelectedActive
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadResponseRestrict
import QG.Scalar.Dynamics.Einstein.Transport.OrbitReachedPrices
import QG.Scalar.Dynamics.Radiation.LargeRadiationStage

/-! `sp:II:dy:fit` and `sp:II:largeball`. The same laboratory reach supports both signed
waits and the high closing observation on the entire sequence, including alternating
energy-flux defects. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Dynamics.Radiation QG.Scalar.Dynamics.Einstein
open Witness QG.Approximation Canonical QG.Spectral
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000
open QG.Scalar.Integration.RegisteredSplitting
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord)

/-- The registered radiation test on every positive clock crossing.
Both uses restrict the single solution to the dates under test. -/
theorem high_endpoints_far {c : Constants} {W : Canonical.RadialDelay.Windows} {δ a : ℝ}
    {G : ℕ → Set RealFrameAmbient → Set RealFrameAmbient}
    {r₀ cap horizon : ℝ} {D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon}
    {axes : WeightedAxes} {m : ℕ → ℕ} {F : FactorFamily (elementaryBoundary c)}
    {p : CutPlan F.finalLaws axes m} {o : OperatingData completedHilbert}
    (ends : ∀ {L b}, SmallSignal L b → HighSignedEndpoints W δ a G D F p o L b)
    {L b : ℕ → ℝ} (hs : SmallSignal L b) :
    BroadFarSteps W δ a D.e (D.background F p o) (D.factors F p o) completedSectors
      L b (fun _ _ => True) := by
  have endpoints {φ : ℕ → ℕ} (hφ : StrictMono φ) :=
    ends (L := L ∘ φ) (b := b ∘ φ)
      ⟨hs.1.comp hφ.tendsto_atTop,hs.2.comp hφ.tendsto_atTop⟩
  constructor
  · intro φ x u v hφ _ hx high t _
    obtain ⟨_,_,_,_,_,_,active,_⟩ :=
      (endpoints hφ).2 hx.response_jet (high.mono fun _ hn => ⟨hn.1,hn.2.1⟩) t
    refine ⟨id,strictMono_id,?_⟩
    intro z hz he y hy
    obtain ⟨w,_,h⟩ := active z hz he y hy
    exact ⟨w,trivial,h⟩
  · intro φ hφ _ s x v hClose hRange hx hFit
    exact (endpoints hφ).1 hClose (hRange.2.2.mono fun _ hn => ⟨hn.1,hn.2.1⟩) hx hFit

set_option backward.isDefEq.respectTransparency false in
/-- Set the laboratory floor before the physical word. On every later cut supply the
original active-step interface of Theorem 4 and the Schwartz response interface of Theorem
3 from one predicate. -/
theorem high_active_prices {N : ℕ} (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
      {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ}
      (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
      (ha : S.blocks.a ≤ highFlightCap c) (wide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
      (angular : HighTrialAngular S.design trial.stages),
      S.blocks.a ≤ broadThinCap c → (∀ᶠ j in atTop, bits j ≤ j) →
      ∀ {E : QG.Scalar.Integration.ScheduleInputs} {cost old : ℕ → ℝ} {price : ℕ → ℕ → ℝ} {power : ℕ},
      WindowTests E (newtonWindowCost cost
        (highStageRate (highSignedRate c C₀ ℓ S.blocks.a bits old)
          (broadThinJointCost ℓ price))) S.design.windows power →
      ∀ {η δ : ℝ} {Z : Choice c C 25 η j₀ S.design.windows}
        {visible : ℕ} (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a),
      0 < δ → TrialOnsets S.design.windows →
      ∀ {motion : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z motion →
      (∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l) →
      let G := (high_solved_menu S trial ha wide angular).choose
      ∃ (lab : ℕ → Set RealFrameAmbient) (P : (ℕ → ℝ) → (ℕ → Amp) → Prop),
        OrbitMenu C Z.window δ S.blocks.a lab P ∧
        (∀ n H, TotallyBounded H → TotallyBounded (G n H)) ∧
        (∀ {L x y}, P L x → BroadLabImage G L x y → P L y) ∧
        ∀ s : Schedule, ∃ floor : ℕ → ℝ, ∀ {space species : ℕ → ℝ} {first : ℕ}
          {shell : ℕ → Op completedHilbert} (Q : PhysicalWord S Y motion s first space species shell),
          floor ≤ space → OrbitTurnPrices Q P ∧
          ∀ {U : UpperClock.Data S.design
            (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
            {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
            {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
            (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
            (bnd : PhysicalRadialBounds S.low U), U.fit = S.fit →
            F.radial = RadialRegistration.factor S.core bnd →
            ∀ {L b}, SmallSignal L b →
            let ops := RadialRegistration.operating S.core o
            let f := D.factors F p ops
            ResponseActiveSteps S Z Q D.e f completedSectors L b ∧
            BroadFarSteps S.design.windows δ S.blocks.a D.e (D.background F p ops) f
              completedSectors L b (fun _ _ => True) ∧
            HighSignedEndpoints S.design.windows δ S.blocks.a G D F p ops L b ∧
            BroadActiveSteps S Z Q D.e (D.background F p ops) f completedSectors L b := by
  filter_upwards [orbit_reached_prices c C] with j₀ reach
  intro A S bits ℓ C₀ trial ha wide angular hCap slow E cost old price power windows
    η δ Z visible Y hδ onsets motion rot pay G
  obtain ⟨hRate,hThin,_⟩ := radiation_stage_prices trial.width slow windows
  obtain ⟨bounded,atCut⟩ :=
    high_selected_endpoints S trial ha wide angular windows hRate onsets hThin hCap slow
  obtain ⟨lab,P,menu,image,priceAt⟩ := reach S Y hδ onsets rot pay G bounded
  refine ⟨lab,P,menu,bounded,image,fun s => ?_⟩
  obtain ⟨floor,ready⟩ := priceAt s
  refine ⟨floor,?_⟩
  intro space species first shell Q hSpace
  obtain ⟨forward,turn⟩ := ready Q hSpace
  refine ⟨turn,?_⟩
  intro U r₀ cap horizon D axes m F p o bnd hU hr L b hs ops f
  have sig {φ : ℕ → ℕ} (hφ : StrictMono φ) : SmallSignal (L ∘ φ) (b ∘ φ) :=
    ⟨hs.1.comp hφ.tendsto_atTop,hs.2.comp hφ.tendsto_atTop⟩
  have ends {l β} (h : SmallSignal l β) := atCut D F p o bnd hU hr h hδ
  have endpoints {φ : ℕ → ℕ} (hφ : StrictMono φ) := ends (sig hφ)
  have reachP := menu.broad
  refine ⟨BroadReachedPrices.response Q reachP forward hs ?_,high_endpoints_far ends hs,ends hs,
    fun φ => P (L ∘ φ),reachP.zero hs.1,?_,?_,?_,reachP.pass L b,?_,?_,?_⟩
  · intro φ x u v hφ hp hx high _ t _
    obtain ⟨w,step,_,_,_,response,_⟩ := (endpoints hφ).2 hx high t
    obtain ⟨_,rfl,h⟩ := response
    exact ⟨id,strictMono_id,_,image hp step,h⟩
  · exact fun _ hp hψ => reachP.comp hp hψ.tendsto_atTop
  · intro φ x z hφ hp hx _
    exact ((reachP.impulses (sig hφ) hp hx).2 z).2
  · intro φ x hφ hp hx _
    exact reachP.flight (sig hφ).1 hp hx
  · refine broad_active_of_forward Q hδ onsets hs (reachP.pass L b) ?_
    intro φ x u v hφ hp hx hLarge j hm
    exact ⟨id,strictMono_id,forward (sig hφ) hp hx.entry hLarge hm⟩
  · intro φ x u v hφ hp hx high t _
    obtain ⟨w,step,_,_,_,_,active,_⟩ := (endpoints hφ).2 hx.response_jet high t
    intro z hz he y hy
    obtain ⟨_,rfl,h⟩ := active z hz he y hy
    exact ⟨_,image hp step,h⟩
  · intro φ hφ _ s x v hClose hRange hx hFit
    exact (endpoints hφ).1 hClose hRange.2.2 hx hFit

end QG.Scalar.Fields
