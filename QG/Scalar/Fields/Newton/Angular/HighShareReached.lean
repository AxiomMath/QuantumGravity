import QG.Scalar.Fields.Newton.Evolution.HighSolvedMenu
import QG.Scalar.Fields.Newton.Angular.HighShareFar
import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialSharedFar

/-! The same reached predicate on both signed histories. The lab
extension is selected before the word, strengths and incident
list. The physical endpoint works on the original index sequence. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Dynamics.Radiation QG.Scalar.Dynamics.Einstein
open Witness QG.Approximation Canonical QG.Spectral
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000
open private high_live_energy_tendsto from QG.Scalar.Fields.Newton.Evolution.HighLiveCurve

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

set_option backward.isDefEq.respectTransparency false in
/-- The signed response for general weighted inputs and the annular
return including its closing insertion. The price of the laboratory
position is independent of the strength and the retained dates. -/
theorem high_selected_reached {P : (ℕ → ℝ) → (ℕ → Amp) → Prop}
    (hImage : ∀ {l x w}, P l x →
      BroadLabImage (high_solved_menu S trial ha hWide hAngular).choose l x w → P l w)
    {L b : ℕ → ℝ} {δ : ℝ} (hs : SmallSignal L b) (hδ : 0 < δ) :
    SharedResponseSteps S.design.windows δ S.blocks.a D.e (D.factors F p ops)
      completedSectors L b (fun φ => P (L ∘ φ)) ∧
    BroadFarSteps S.design.windows δ S.blocks.a D.e (D.background F p ops)
      (D.factors F p ops) completedSectors L b (fun φ => P (L ∘ φ)) := by
  obtain ⟨γ,hγ,enter⟩ := (high_solved_menu S trial ha hWide hAngular).choose_spec.2
  have sig {φ : ℕ → ℕ} (hφ : StrictMono φ) : SmallSignal (L ∘ φ) (b ∘ φ) :=
    ⟨hs.1.comp hφ.tendsto_atTop,hs.2.comp hφ.tendsto_atTop⟩
  have step {l d : ℕ → ℝ} {x v : ℕ → Amp} {u : Amp} (signal : SmallSignal l d)
      (jet : ResponseShareJet c S.design.windows δ S.blocks.a l d x u v)
      (range : BroadTrialRange c S.design.windows l x) (t : ℝ) :
      ResponseHighWait (X := base c) D.e S.design.windows δ S.blocks.a (D.factors F p ops)
        completedSectors l d (fun w => P l x → P l w) x u t ∧
      BroadActiveWait D.e (lateShear c) S.design.windows δ S.blocks.a (D.factors F p ops)
        completedSectors l d (fun w => P l x → P l w) x u t := by
    have hFloor := range.mono fun _ hn => And.intro hn.1 hn.2.1
    obtain ⟨B,hLive⟩ := broad_trial_bank S trial (x := x) signal.1 hFloor
    obtain ⟨y,z,grad,_,arc,response,active⟩ :=
      high_selected_wait S trial D F p o bnd hU hr ha hWide hAngular
        windows hRate hW hPay hCap hSlow signal hδ jet range t hLive
    have hd := tendsto_nhds_of_tendsto_nhdsWithin signal.2
    have unit := orbit_bounded_input (high_orbit_entry
      (hd.abs.eventually_le_const (by simp)) jet.entry)
    have hSmall := ((high_live_energy_tendsto c jet.entry.input hd 6).const_mul
      (1+(|t|+1))).eventually_le_const (by simpa only [mul_zero] using hγ : (1+(|t|+1))*0 < γ)
    have image := enter (s := fun _ => t) (p := fun n => toAmp c (z n t))
      signal.1 unit (abs_nonneg t) (hFloor.mono fun _ hn => hn.2) hLive arc hSmall
      (.of_forall fun _ => ⟨le_rfl,rfl⟩)
    have move : P l x → P l (fun n => toAmp c (z n t)) := fun hp => hImage hp image
    constructor
    · obtain ⟨w,rfl,rest⟩ := response
      exact ⟨_,move,rest⟩
    · intro a ha he p hp
      obtain ⟨w,rfl,rest⟩ := active a ha he p hp
      exact ⟨_,move,rest⟩
  refine ⟨?_,?_,?_⟩
  · intro φ x u v hφ _ jet range t _
    exact ⟨id,strictMono_id,(step (sig hφ) jet range t).1⟩
  · intro φ x u v hφ hp jet range t _
    refine ⟨id,strictMono_id,?_⟩
    intro a hAnn he q hq
    obtain ⟨w,move,rest⟩ := (step (sig hφ) jet.response_jet range t).2 a hAnn he q hq
    exact ⟨w,move hp,rest⟩
  · intro φ hφ _ s x v hClose hRange hx hFit w
    have h := hRange.2.2
    have hGrad := high_selected_trial_estimate S trial ha hWide hAngular hW
    have hCone := ha.trans (high_flight_cap c).2
    obtain ⟨r,hw⟩ := returnWave_of_closing (D.background F p ops) s hClose
    obtain ⟨g,hRay,hPrice,hTime⟩ := broad_trial_return S trial D F p o bnd hU hr
      windows hRate hW hGrad (hCone.trans (high_cone_cap c).2) hSlow
      (sig hφ) hx.entry (h.mono fun _ hn => ⟨hn.1,hn.2.1⟩) (h.mono fun _ hn => hn.2.2)
      hw hFit (fun _ => high_cone_trial c S trial hCone hWide (sig hφ) hx.entry)
    exact ⟨g,broadTrialEnergy S trial,hRay,hPrice,hTime⟩

end QG.Scalar.Fields
