import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseSignedTracks
import QG.Scalar.Dynamics.Einstein.Response.ResponseShareWaits
import QG.Scalar.Dynamics.Radiation.ThinShells.BroadSelectedShare
import QG.Scalar.Dynamics.Radiation.ThinShells.BroadSelectedFlat
import QG.Scalar.Dynamics.Radiation.Counting.SharpMarkedPrefix

/-! The two response comparisons on the selected Einstein slab.
The small-history branch and all waits with small incident clock
use the actual installed radial product. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open Radiation

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation Fields QG.Spectral
open QG.Canonical.BindingRanges
open QG.Scalar.Geometry (CalibrationFit)
open QG.Scalar.Integration
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open private broad_factor_low from QG.Scalar.Dynamics.Radiation.ThinShells.BroadSelectedShare
open RegisteredEnergyOrigin (Probe Grants operating)

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {collision : CollisionData} (S : RadialRegistration.Selection c collision)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (rad : PhysicalRadialBounds S.low U)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (V : FactorMap (elementaryBoundary c))
    (binding clock occupied emission : FactorMap (elementaryBoundary c))
    {N : ℕ} {τ : ℝ}
    {W : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table W N}
    {O : RegisteredReserveInputs (.marked T)} (A : Marked.Opening O) (H : A.Bounds)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)
    {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)


open RegisteredSplitting (outerWord)
open RegisteredNearby (NewtonRows PhysicalWord)

variable {δ : ℝ} {visible : ℕ}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D₀ D₁ : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first D₀ D₁ shell)


open Canonical.RadialDelay (Windows)

/-- The outstanding one-turn and nonzero one-wait estimates.
The admissible entrances may be restricted to a reached family. -/
def ResponseUpperSteps {X : Realized c} (f : Factors X) (T : Sectors X.H)
    (L b : ℕ → ℝ) : Prop :=
  ∃ P : (ℕ → Amp) → Prop, P 0 ∧
    (∀ {p}, P p → BroadEntry c L b p → ∀ z : Label,
      P (fun n => scaleKickCentre (lateShear c) (L n) (p n + b n • amplitude c.hbar z))) ∧
    (∀ {p}, P p → BroadEntry c L b p → P (fun n => responseUndo (lateShear c) (L n) (p n))) ∧
    (∀ {p}, P p → BroadEntry c L b p → BroadLowClock c S.design.windows L p →
      ∀ t : ℝ, P (fun n => freeFlight t (p n))) ∧
    BroadPairTurns Q L b P ∧
    ∀ {x u v}, P x → ResponseShareJet c S.design.windows δ S.blocks.a L b x u v →
      ¬ BroadLowClock c S.design.windows L x → ∀ t : ℝ, t ≠ 0 →
        ResponseShareWait cube Z.window S.design.windows δ S.blocks.a f T L b P x u t

set_option backward.isDefEq.respectTransparency false in
theorem response_tracks_factors (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hW : TrialOnsets S.design.windows) (hδ : 0 < δ)
    (power : PowerPlacementFix (base c) S.design.windows (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R).map)
    {R : ℝ} (hr : 0 < R) {L b : ℕ → ℝ} (hs : SmallSignal L b) :
    let P := calibratedPrincipal S cal rad (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)) V
    let F := P.extend binding clock occupied emission
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let f := D.factors F plans.1 (op .final)
    let e := D.background F plans.1 (op .final)
    RareReturnPrefixSquareFixation F R →
    (Tendsto (fun n => (b n)^2 * (1+(S.design.windows.stage ((L n)^5):ℝ))) atTop (𝓝 0) ∨
      ResponseUpperSteps S Z Q f completedSectors L b) →
    ∀ d, ResponseBroadTrack (D.field F plans.1 (op .final)) e L b d := by
  intro P F plans op f e hPrefix hStage
  let X := D.final F plans.1 (op .final)
  let p := RadialRegistration.atCut F plans.1 (op .final) S.core.fullSignedPackets
  let pack : Packets X := ⟨p.inject,p.same,p.others,p.measure,p.coarea⟩
  have hCoeff := pulseCoefficientLimit pack rfl Z.scheduled (newton_cubic_contacts cube Z.window) e
  obtain ⟨_,hLow⟩ := broad_factor_low S cal rad Z V binding clock occupied emission m k ps G D Q
  have hBounds : Canonical.FactorBounds f :=
    F.controlsAt (cutPowerCore c) (op .final) plans.1.registeredApproximation

  let field := D.field F plans.1 (op .final)
  have hAssign : Assigned X f :=
    (F.finalLaws.registeredAssignment plans.1 (op .final)
      (registeredFactors F plans.1 (op .final)) rfl rfl).1.2.2
  have hFix : ∀ v, QG.Scalar.Integration.SquareCap X R v → pulsePrefix f v = v := hPrefix
  have hSoft : ∀ {x}, BroadEntry c L b x → BroadLowClock c S.design.windows L x → ∀ t : ℝ,
      BroadTransfer X completedSectors L (broadFrameLabel c L x)
        (broadFrameLabel c L (fun n => freeFlight t (x n))) (fun n => pulseRadialWait f (L n*t)) := by
    exact fun hu hl t => ((hLow hs hu hl).1 t).1
  have hb := hs.2.mono_right nhdsWithin_le_nhds
  rcases hStage with hsmall | hSteps
  · obtain ⟨j,hj,hMeet⟩ := broad_linear_meeting c hs.1
    have hu : ∀ᶠ n in atTop, L n ≤ 1*L n := .of_forall fun _ => by rw [one_mul]
    have hm := (broad_meeting_radii hs.1 hs.1 one_pos hu hMeet).2.mono fun _ h => h.1
    refine response_entry_tracks field e (S := completedSectors) (B := whiteBasis) rfl rfl
      hAssign (f := f) hBounds hr hFix cube Z.scheduled hCoeff hδ S.fit.region.a_pos
      hs hsmall hMeet hm ?_ ?_
    · intro u v sign hEntry hPass
      obtain ⟨⟨U',hU⟩,_⟩ := hPass.flatInstalled Q hF power hs.1 hb hsmall hEntry
        (fun hx hArc ht => hx.flatArc Y hF hPay hδ S.fit.region.a_pos hs.1 hb hj hm hsmall hArc ht)
      exact ⟨U',hU.graph,hU.price⟩
    · exact fun hu => hSoft hu (hu.soft S.design.windows hs.1 hb hsmall)
  · obtain ⟨Reached,h₀,hKick,hUndo,hFree,hPair,hHigh⟩ := hSteps
    have hTurns : BroadShareTurns cube Z.window δ S.blocks.a f completedSectors L b Reached := by
      apply hPair.turns Q hF hPay hδ power hs
      intro u v sign h
      obtain ⟨⟨U',hU⟩,hVac⟩ := h
      exact ⟨⟨U',hU.graph,hU.price⟩,hVac⟩
    refine response_share_tracks field e (S := completedSectors) (B := whiteBasis) rfl rfl
      hAssign (f := f) hBounds hr hFix cube Z.scheduled hCoeff hW hδ S.fit.region.a_pos
      hs h₀ hKick hUndo hTurns ?_
    exact response_share_waits Z.scheduled hδ S.fit.region.a_pos hs
      (fun hp hu hl t => ⟨hFree hp hu hl t,hSoft hu hl t⟩) hHigh

set_option backward.isDefEq.respectTransparency false in
theorem response_tracks_selected (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hW : TrialOnsets S.design.windows) (hδ : 0 < δ)
    (power : PowerPlacementFix (base c) S.design.windows (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R).map)
    {R : ℝ} (hr : 0 < R) {L b : ℕ → ℝ} (hs : SmallSignal L b) :
    let P := calibratedPrincipal S cal rad (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)) V
    let F := A.family H P
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let f := D.factors F plans.1 (op .final)
    let e := D.background F plans.1 (op .final)
    RareReturnPrefixSquareFixation F R →
    (Tendsto (fun n => (b n)^2 * (1+(S.design.windows.stage ((L n)^5):ℝ))) atTop (𝓝 0) ∨
      ResponseUpperSteps S Z Q f completedSectors L b) →
    ∀ d, ResponseBroadTrack (D.field F plans.1 (op .final)) e L b d := by
  intro P F
  exact response_tracks_factors S cal rad Z V F.binding F.clockRotation F.occupied F.emission
    m k ps G D Q hF hPay hW hδ power hr hs

end QG.Scalar.Dynamics.Einstein
