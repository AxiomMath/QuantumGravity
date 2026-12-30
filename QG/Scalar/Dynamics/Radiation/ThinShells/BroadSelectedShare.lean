import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadPairTurns
import QG.Scalar.Dynamics.Radiation.Shares.BroadShareReturn
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadHighWaits
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadLowComplement
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadSquareTime
import QG.Scalar.Dynamics.Radiation.ThinShells.BroadSelectedFree

/-! Construct the upper-clock history from one-turn and one-wait
estimates at the reached centres of the registered word. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation Fields QG.Spectral
open QG.Canonical.BindingRanges
open QG.Scalar.Geometry (CalibrationFit)
open QG.Scalar.Integration
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open private rareReturn_registered_radial_lowerGain from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower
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

/-- The nonlinear estimates refer only to reached centres. The zero-date
wait and every wait with a small incident clock are supplied below. -/
def BroadUpperSteps {X : Realized c} (e : Canonical.Background X)
    (f : Factors X) (T : Sectors X.H) (L b : ℕ → ℝ) : Prop :=
  ∃ Reached : (ℕ → Amp) → Prop, Reached 0 ∧
    (∀ {p z}, Reached p → BroadEntry c L b p → Annular (amplitude c.hbar z) →
      Reached (broadKick (lateShear c) L b z p)) ∧
    (∀ {p}, Reached p → BroadEntry c L b p → BroadLowClock c S.design.windows L p →
      ∀ t : ℝ, Reached (fun n => freeFlight t (p n))) ∧
    BroadPairTurns Q L b Reached ∧
    BroadHighWaits (Y := X) e (lateShear c) S.design.windows δ S.blocks.a f T L b Reached ∧
    (¬ Tendsto (fun n => (b n)^2 * Real.sqrt (1+(S.design.windows.stage (L n^5):ℝ))) atTop (𝓝 0) →
      BroadShareObservation e S.design.windows δ S.blocks.a f T L b
        (fun p => Reached p ∧ ¬ BroadLowClock c S.design.windows L p))

set_option backward.isDefEq.respectTransparency false in
private theorem broad_factor_low :
    let P := calibratedPrincipal S cal rad (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)) V
    let F := P.extend binding clock occupied emission
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let X := D.final F plans.1 (op .final)
    let f := D.factors F plans.1 (op .final)
    PulseCoefficientLimit (x := base c) D.e Z.window completedSectors (newtonCubicContact cube Z.window)
      (lateShear c) ∧
    ∀ {L b x}, SmallSignal L b → BroadEntry c L b x → BroadLowClock c S.design.windows L x →
      let y := fun n => toEnergy c (x n)
      (∀ t : ℝ, BroadMotion X completedSectors L (broadFrameLabel c L x)
        (broadFrameLabel c L (fun n => freeFlight t (x n)))
        (fun n => pulseRadialWait f (L n*t))) ∧
      BroadTimeSteps f completedSectors L b y y (fun n => normAmp (y n)^2) := by
  intro P F plans op X f
  let e := D.background F plans.1 (op .final)
  let p := RadialRegistration.atCut F plans.1 (op .final) S.core.fullSignedPackets
  let pack : Packets X := ⟨p.inject,p.same,p.others,p.measure,p.coarea⟩
  have hCoeff := pulseCoefficientLimit pack rfl Z.scheduled (newton_cubic_contacts cube Z.window) e
  let o := RadialRegistration.operating S.core (op .final)
  let x := finalCut F plans.1 o
  let f₀ := registeredFactors F plans.1 o
  let radial := rareReturnRegisteredRadial S rad F rfl plans.1 (op .final)
  have hGain := rareReturn_registered_radial_lowerGain S rad F rfl plans.1 (op .final)
  have hCal := RegisteredOpeningColumns.calibratedAt S cal rad F plans.1 plans.2 ps G rfl rfl
  obtain ⟨d₀,hd₀,hForward,hReverse⟩ :=
    closingList_registered_radial_homogeneous hCal.core hCal.generator radial hGain.2.1
  have hBounds : Canonical.FactorBounds f₀ :=
    F.controlsAt (cutPowerCore c) (op .final) plans.1.registeredApproximation
  have hControl := (hBounds f₀.radial (by simp)).1
  have hUpper := rareReturn_registered_upperInsertionGain S rad F rfl plans.1 (op .final)
  have hOrders := fun i : ℕ => registeredRadialProduct_power F plans.1 o
    radial (hGain.1 false) (Nat.cast_nonneg i)
  have hJoint : JointOrders x.F f₀.radial := ⟨hCal.powers,hCal.inverse⟩

  refine ⟨hCoeff,?_⟩
  intro L b x hs hEntry hl y
  refine ⟨?_,broad_label_soft_steps radial completedSectors rfl hControl
    (fun loss hl hl' i => hGain.2.2 (loss := loss) hl hl' 0 i) hUpper
    hd₀ hForward hReverse hOrders hEntry hs hl⟩
  intro t
  obtain ⟨⟨U',hU⟩,hVac⟩ := broad_label_soft_motion radial completedSectors rfl hControl
    (fun loss hl hl' i => hGain.2.2 (loss := loss) hl hl' 0 i) hUpper
    hd₀ hForward hReverse hOrders hJoint hEntry hs hl t
  exact ⟨⟨U',hU.graph,hU.price⟩,hVac⟩

set_option backward.isDefEq.respectTransparency false in
/-- The chosen lower radial estimates, for use at any reached input or
closing label along any strict subsequence. -/
theorem broad_registered_low :
    let P := calibratedPrincipal S cal rad (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)) V
    let F := A.family H P
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let X := D.final F plans.1 (op .final)
    let f := D.factors F plans.1 (op .final)
    PulseCoefficientLimit (x := base c) D.e Z.window completedSectors (newtonCubicContact cube Z.window)
      (lateShear c) ∧
    ∀ {L b x}, SmallSignal L b → BroadEntry c L b x → BroadLowClock c S.design.windows L x →
      let y := fun n => toEnergy c (x n)
      (∀ t : ℝ, BroadMotion X completedSectors L (broadFrameLabel c L x)
        (broadFrameLabel c L (fun n => freeFlight t (x n)))
        (fun n => pulseRadialWait f (L n*t))) ∧
      BroadTimeSteps f completedSectors L b y y (fun n => normAmp (y n)^2) := by
  intro P F
  exact broad_factor_low S cal rad Z V F.binding F.clockRotation
    F.occupied F.emission m k ps G D Q

set_option backward.isDefEq.respectTransparency false in
theorem broad_share_of_selected (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hW : TrialOnsets S.design.windows) (hδ : 0 < δ)
    (power : PowerPlacementFix (base c) S.design.windows (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R).map)
    {L b : ℕ → ℝ} (hs : SmallSignal L b) :
    let P := calibratedPrincipal S cal rad (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)) V
    let F := A.family H P
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let f := D.factors F plans.1 (op .final)
    let e := D.background F plans.1 (op .final)
    BroadUpperSteps S Z Q e f completedSectors L b →
    ∀ {u r}, closing c u → Canonical.ReturnWave e u r →
      BroadFittedPath e f completedSectors (lateShear c) u L b := by
  intro P F plans op f e hSteps u rWave hclose hr
  obtain ⟨Reached,h₀,hK,hFree,hPair,hHigh,hObs⟩ := hSteps
  let X := D.final F plans.1 (op .final)
  obtain ⟨hCoeff,hLowSteps⟩ := broad_registered_low S cal rad Z V A H m k ps G D Q
  have hTurns : BroadShareTurns cube Z.window δ S.blocks.a f completedSectors L b Reached := by
    apply hPair.turns Q hF hPay hδ power hs
    intro p q sign h
    obtain ⟨⟨U',hU⟩,hVac⟩ := h
    exact ⟨⟨U',hU.graph,hU.price⟩,hVac⟩
  have hWaits : BroadShareWaits cube Z.window S.design.windows δ S.blocks.a f completedSectors
      L b Reached := by
    apply BroadHighWaits.all (e := D.e) (B := lateShear c) (X := X) (f := f) (S := completedSectors)
      hHigh hs hCoeff
    · intro p hp hEntry hl t
      exact ⟨hFree hp hEntry hl t,(hLowSteps hs hEntry hl).1 t⟩
    · intro p u' v h hp t
      exact h.low_complement cube Z.window hδ S.fit.region.a_pos hs hp t
  obtain ⟨y,v,hReach,hy,hPath,hFit⟩ := broad_share_return (e := D.e) (X := X) (f := f)
    (S := completedSectors) Z.scheduled hW hδ
    S.fit.region.a_pos hs hK hTurns hWaits h₀ hCoeff hclose hr
  by_cases hLow : BroadLowClock c S.design.windows L y
  · have hTime := (hLowSteps hs hy.entry hLow).2
    exact broad_fitted_free (X := X) (e := e) (f := f) (S := completedSectors) hFit hPath hTime
  have hSmall := fun h => hLow (hFit.low_square (W := S.design.windows) hr hs h)
  exact BroadShareObservation.path (X := X) (e := e) (f := f) (S := completedSectors)
    (P := fun p => Reached p ∧ ¬ BroadLowClock c S.design.windows L p)
    (hObs hSmall) hclose ⟨hReach,hLow⟩ hy hPath hFit

end QG.Scalar.Dynamics.Radiation
