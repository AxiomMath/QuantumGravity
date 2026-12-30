import QG.Scalar.Integration.Experiments.RegisteredLaboratoryHead
import QG.Scalar.Integration.Experiments.RegisteredLaboratoryReadings
import QG.Scalar.Integration.Experiments.RegisteredNewtonPrefix

/-! The two registered cuts and the measured laboratory on the exchanged placement. -/

noncomputable section

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields QG.Scalar.Laboratory Scattering
open Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open QG.Scalar.Measurements.Laboratory
open RegisteredNearby
open RegisteredSplitting (outerWord)
open RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)
open private waveConclusion_of_selection from QG.Scalar.Integration.Calibration.RegisteredSelectedWaves

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

private theorem newton_of_cut {c : Constants} (r : Registration c)
    {k : ℕ → ℕ} (q : CutPlan r.F.stopLaws r.Y k) (t : OperatingData completedHilbert)
    (sectors : LowSectorIdentities r.F) (orders : RegisteredCutOrders r.x)
    (low : NewtonLowSquare r.factors completedSectors (Barriers.threshold c (r.D.e.bound * r.D.e.small)))
    (kicks : NewtonKicks r.field (r.D.background r.F r.p r.o))
    (readings : NewtonPathReadings r.field (r.D.background r.F r.p r.o) completedSectors) :
    NewtonRegistration r.field r.factors (r.D.background r.F r.p r.o) r.D.S completedSectors := by
  obtain ⟨_, _, scalar, arrays, assigned, bounds, supports, _, _, stopped, _⟩ :=
    ChartRestriction.pair r.D.positive r.D.chart r.F r.p q r.o t
  exact ⟨readings, scalar, arrays, assigned, bounds, supports sectors, stopped, rfl, orders,
    r.D.flow, r.D.grad, r.D.linearizes, r.D.finite, r.D.centres r.F r.p r.o le_rfl, low, kicks⟩

private theorem measured_of_registration {c : Constants} {r : Registration c}
    {P₁ P₂ : ℕ → JointPrice} {lab : ElementaryPlan c P₁ P₂}
    (installed : lab.Installed r)
    (newton : NewtonRegistration r.field r.factors (r.D.background r.F r.p r.o) r.D.S completedSectors)
    (selected : Canonical.RadialAssignment.Selected r.field r.factors)
    (scattering : Canonical.Scattering r.field r.factors)
    (book : Canonical.ScatteringWith true r.field r.factors)
    (ends : Canonical.RadialGroup.RadialEnds r.factors)
    (principal : Canonical.ExtraRotation.Principal r.factors)
    (laboratory : Canonical.Laboratory r.field) : MeasuredLaboratory r lab := by
  obtain ⟨measured, tensor⟩ := newton_calibration_of_kicks_and_terminal_rms r.field
    (r.D.background r.F r.p r.o) newton.kicks newton.terminal
  exact ⟨installed, newton, selected, scattering, book, ends, principal, laboratory, measured, tensor,
    QG.Scalar.Measurements.Area.areaSlope r.field (r.D.background r.F r.p r.o) measured newton.assigned
      completedSectors whiteBasis newton.boundary newton.upper.form⟩

/-- The exchanged placement supplies both cut orders and the strict square
fixation. The Newton readings complete the measurement on this same cut. -/
theorem exchanged_readings {c : Constants} {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) {A : CollisionData} {ρ : ℝ}
    (collision : SmoothMixedCollision c A ρ)
    (S : RadialRegistration.Selection c (adjusted A collision.adjustment))
    (h₀ : A.adjust = 0)
    (prices : ∀ {x : Realized c} (p : Packets x), LateOrdinaryRows p (adjusted A collision.adjustment))
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (hU : U.fit = S.fit) (action : FittedFieldAction S.fit)
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → NewtonLocalGroup c} {s : Schedule} {first : ℕ} {d d' : ℕ → ℝ}
    {shell : ℕ → Op completedHilbert} (word : PhysicalWord S Y motion s first d d' shell)
    {τ : ℝ} {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (base c) QG.Scalar.Binding.radiusCalibration τ}
    {N : ℕ} (T : QG.Scalar.Binding.PrivateBinding.Table sched N)
    (V I : FactorMap (elementaryBoundary c))
    (hI : I.map = LinearIsometryEquiv.refl ℂ completedHilbert.E)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)
    {P₁ P₂ : ℕ → JointPrice} (lab : ElementaryPlan c P₁ P₂) {e : ℝ} :
    let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
    let bind := QG.Scalar.Binding.PrivateBinding.bind T
    let F := (calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) V).extend bind I I I
    let p := (registeredPlans F m k).1
    let q := (registeredPlans F m k).2
    let o := operating S F ps G
    let r := QG.Scalar.Measurements.Laboratory.registered D F p (o .final)
    let J := Barriers.threshold c (D.e.bound * D.e.small)
    RadialRegistration.FieldTail Q V bind I I I →
    0 < e →
    (∀ X ∈ [I.map, I.map, I.map.symm, bind.map, V.map, Q.map],
      ∀ v, boundedEnergy (base c) e v → X v = v) →
    NewtonPlacementBounds c ((((I.map.trans I.map).trans I.map.symm).trans bind.map).trans V.map) J →
    lab.Installed r →
    waveConclusion S F p q ps G ∧
    (D.final F p (o .final)).Q.cutoff.chart = (D.stopped F q (o .stopped)).Q.cutoff.chart ∧
    RegisteredCutOrders (D.stopped F q (o .stopped)) ∧ RegisteredCutOrders r.x ∧
    NewtonLowSquare r.factors completedSectors J ∧
    QG.Scalar.Dynamics.Radiation.RareReturnPrefixSquareFixation F (Real.sqrt (J/2)) ∧
    Canonical.RadialAssignment.Selected r.field r.factors ∧
    Canonical.Scattering r.field r.factors ∧ Canonical.ScatteringWith true r.field r.factors ∧
    Canonical.RadialGroup.RadialEnds r.factors ∧
    Canonical.ExtraRotation.Principal r.factors ∧
    Canonical.Laboratory r.field ∧
    (NewtonKicks r.field (D.background F p (o .final)) →
      NewtonPathReadings r.field (D.background F p (o .final)) completedSectors →
      MeasuredLaboratory r lab) := by
  intro Q bind F p q o r J tail he fixes placement installed
  obtain ⟨orders, low⟩ := newton_placement_orders D S word (S.bounds U hU) F rfl rfl
    placement p (o .final)
  have sectors : LowSectorIdentities F := tail.low
  have waves : waveConclusion S F p q ps G :=
    waveConclusion_of_selection S cal (S.bounds U hU) F p q ps G sectors rfl rfl
  have hJ : 0 < J := Barriers.threshold_pos c _
  obtain ⟨selected, scattering, book, ends, principal⟩ :=
    laboratory_scattering D collision S h₀ prices cal hU action Z Q V bind I I I m k ps G tail he fixes
  have laboratory : Canonical.Laboratory r.field := installed.conclusions.1
  refine ⟨waves, (D.common F p q (o .final) (o .stopped)).1,
    laboratory_stopped_orders D F hI hI p q (o .final) (o .stopped) orders,
    orders, low, newton_prefix D F p (o .final) hJ low, selected, scattering, book, ends,
    principal, laboratory, ?_⟩
  intro kicks readings
  have newton := newton_of_cut r q (o .stopped) sectors orders low kicks readings
  exact measured_of_registration installed newton selected scattering book ends principal laboratory

end QG.Scalar.Integration.Marked
