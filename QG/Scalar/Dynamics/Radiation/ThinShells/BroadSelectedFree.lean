import QG.Scalar.Dynamics.Radiation.SoftModes.PowerSelected
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadFreePath
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadInstalledPass
import QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadEntrySoft

/-! The actual regular and radial maps on the lower-clock branch
of the inverse-subpower comparison. -/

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

set_option backward.isDefEq.respectTransparency false in
/-- Register the regular comparison on each entry and use both radial bounds
and the time insertion of the same selection. -/
private theorem broad_free_assembled (hδ : 0 < δ) {L b d : ℕ → ℝ} (hs : SmallSignal L b)
    (hsmall : Tendsto (fun n => (b n)^2*(1+(S.design.windows.stage ((L n)^5):ℝ))) atTop (𝓝 0))
    {B : ℝ} (hB : 0 < B)
    (hu : ∀ᶠ n in atTop, d n ≤ B*L n) {j : ℕ → ℕ}
    (hm : ∀ᶠ n in atTop, d n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d n)
    (hReg : ∀ {p q : ℕ → Amp} {z : Bool}, BroadEntry c L b p →
      BroadProfilePass cube Z.window δ S.blocks.a j z L p q →
      let U := (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)).map
      BroadMotion (base c) completedSectors L (broadFrameLabel c L p) (broadFrameLabel c L q)
        (fun _ => if z then U else U.symm)) (u : History) :
    let P := calibratedPrincipal S cal rad (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)) V
    let F := P.extend binding clock occupied emission
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let f := D.factors F plans.1 (op .final)
    let e := D.background F plans.1 (op .final)
    ∃ y, BroadFreePath cube Z.window δ S.blocks.a j (lateShear c) L b u 0 y ∧
      BroadEntry c L b y ∧
      (FittedReturn e u b (fun n => toEnergy c (y n)) →
        BroadFittedPath e f completedSectors (lateShear c) u L b) := by
  intro P F plans op f e
  have hb := hs.2.mono_right nhdsWithin_le_nhds
  obtain ⟨y,hY,hy⟩ := broad_free_path cube Z.scheduled hδ S.fit.region.a_pos
    (lateShear c) hs.1 hb hB hu hm u (BroadEntry.zero c L b)
  refine ⟨y,hY,hy,?_⟩
  intro hEnd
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
  have hHistory : BroadHistory f completedSectors (lateShear c) L b u
      (broadFrameLabel c L 0) (broadFrameLabel c L y) := by
    apply hY.history Z.scheduled hs (BroadEntry.zero c L b)
    · intro p q z hp h
      obtain ⟨⟨U',hU⟩,hVac⟩ := hReg hp h
      exact ⟨⟨U',hU.graph,hU.price⟩,hVac⟩
    · intro p hp T
      obtain ⟨⟨U',hU⟩,hVac⟩ := broad_entry_soft_motion radial completedSectors rfl hControl
        (fun loss hl hl' i => hGain.2.2 (loss := loss) hl hl' 0 i) hUpper
        hd₀ hForward hReverse hOrders hJoint hp hs hsmall T
      exact ⟨⟨U',hU.graph,hU.price⟩,hVac⟩
  rw [broad_frame_zero] at hHistory
  have hTime := broad_entry_soft_steps radial completedSectors rfl hControl
    (fun loss hl hl' i => hGain.2.2 (loss := loss) hl hl' 0 i) hUpper
    hd₀ hForward hReverse hOrders hy hs hsmall
  exact broad_fitted_free hEnd hHistory hTime

set_option backward.isDefEq.respectTransparency false in
/-- The three final factors and both radial estimates are supplied by
the registration. The first two factors are tested on an incoming
displacement and the endpoint is tested before multiplying by L. -/
theorem broad_free_of_selected (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hδ : 0 < δ) {L b d : ℕ → ℝ} (hs : SmallSignal L b)
    (hsmall : Tendsto (fun n => (b n)^2*(1+(S.design.windows.stage ((L n)^5):ℝ))) atTop (𝓝 0))
    (hd : Tendsto d atTop atTop) {B : ℝ} (hB : 0 < B)
    (hu : ∀ᶠ n in atTop, d n ≤ B*L n) {j : ℕ → ℕ}
    (hm : ∀ᶠ n in atTop, d n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d n)
    (hPair : ∀ {x}, BroadEntry c L b x → BroadPairAgreement Q j L x) (u : History) :
    let P := calibratedPrincipal S cal rad (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)) V
    let F := A.family H P
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let f := D.factors F plans.1 (op .final)
    let e := D.background F plans.1 (op .final)
    ∃ y, BroadFreePath cube Z.window δ S.blocks.a j (lateShear c) L b u 0 y ∧
      BroadEntry c L b y ∧
      (FittedReturn e u b (fun n => toEnergy c (y n)) →
        BroadFittedPath e f completedSectors (lateShear c) u L b) := by
  let F := A.family H (calibratedPrincipal S cal rad (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)) V)
  refine broad_free_assembled S cal rad Z V F.binding F.clockRotation F.occupied F.emission
    m k ps G D Q hδ hs hsmall hB hu hm ?_ u
  intro p q z hp h
  have hb := hs.2.mono_right nhdsWithin_le_nhds
  have hEntry : BroadEntry c L b (if z then p else q) := by
    split
    · exact hp
    · exact h.entry Z.scheduled hs.1 hp
  exact h.installed Q hF hPay hδ hs.1 hb hd hB hu hm hp (hPair hEntry)

end QG.Scalar.Dynamics.Radiation
