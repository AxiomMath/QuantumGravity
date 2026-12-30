import QG.Scalar.Dynamics.Radiation.ThinShells.BroadSelectedFree
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadFreeReturn
import QG.Scalar.Dynamics.Radiation.Profiles.BroadFlatMotion
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadFlatPass

/-! Lower-clock fitted returns, including both signed installed passes and
the endpoint before taking any charge or moment. -/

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

open private broad_free_assembled from QG.Scalar.Dynamics.Radiation.ThinShells.BroadSelectedFree

set_option backward.isDefEq.respectTransparency false in
private theorem broad_flat_of_factors (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hδ : 0 < δ)
    (power : PowerPlacementFix (base c) S.design.windows (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R).map)
    {L b : ℕ → ℝ} (hs : SmallSignal L b)
    (hsmall : Tendsto (fun n => (b n)^2*(1+(S.design.windows.stage ((L n)^5):ℝ))) atTop (𝓝 0)) :
    let P := calibratedPrincipal S cal rad (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)) V
    let F := P.extend binding clock occupied emission
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let f := D.factors F plans.1 (op .final)
    let e := D.background F plans.1 (op .final)
    ∀ {u r}, closing c u → Canonical.ReturnWave e u r →
      BroadFittedPath e f completedSectors (lateShear c) u L b := by
  intro P F plans op f e u r₀ hclose hr
  have hb := hs.2.mono_right nhdsWithin_le_nhds
  obtain ⟨j,hj,hMeet⟩ := broad_linear_meeting c hs.1
  have hu : ∀ᶠ n in atTop, L n ≤ 1*L n := .of_forall fun _ => by rw [one_mul]
  have hm := (broad_meeting_radii hs.1 hs.1 one_pos hu hMeet).2.mono fun _ h => h.1
  have hReg := broad_free_assembled S cal rad Z V binding clock occupied emission
    m k ps G D Q hδ hs hsmall one_pos hu hMeet
    (fun hp h => h.flatInstalled Q hF power hs.1 hb hsmall hp
      (fun hx hArc ht => hx.flatArc Y hF hPay hδ S.fit.region.a_pos hs.1 hb hj hm hsmall hArc ht)) u
  obtain ⟨y,hY,_,hEnd⟩ := hReg
  let x := D.final F plans.1 (op .final)
  let p := RadialRegistration.atCut F plans.1 (op .final) S.core.fullSignedPackets
  let pack : Packets x := ⟨p.inject,p.same,p.others,p.measure,p.coarea⟩
  have hCoeff := pulseCoefficientLimit pack rfl Z.scheduled (newton_cubic_contacts cube Z.window) e
  exact hEnd (hY.fitted Z.scheduled hδ S.fit.region.a_pos hs hsmall hm hCoeff hclose hr)

set_option backward.isDefEq.respectTransparency false in
/-- When the incident square times the stage tends to zero, the whole
fitted path follows from the selected factors on the original slab. -/
theorem broad_flat_of_selected (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hδ : 0 < δ)
    (power : PowerPlacementFix (base c) S.design.windows (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R).map)
    {L b : ℕ → ℝ} (hs : SmallSignal L b)
    (hsmall : Tendsto (fun n => (b n)^2*(1+(S.design.windows.stage ((L n)^5):ℝ))) atTop (𝓝 0)) :
    let P := calibratedPrincipal S cal rad (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)) V
    let F := A.family H P
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let f := D.factors F plans.1 (op .final)
    let e := D.background F plans.1 (op .final)
    ∀ {u r}, closing c u → Canonical.ReturnWave e u r →
      BroadFittedPath e f completedSectors (lateShear c) u L b :=
  let F := A.family H (calibratedPrincipal S cal rad (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)) V)
  broad_flat_of_factors S cal rad Z V F.binding F.clockRotation F.occupied F.emission
    m k ps G D Q hF hPay hδ power hs hsmall

end QG.Scalar.Dynamics.Radiation
