import QG.Scalar.Laboratory.NewtonBlockRegistration
import QG.Scalar.Integration.Experiments.RegisteredMarkedInstallation
import QG.Scalar.Integration.Placement.RegisteredFixedBypass
import QG.Scalar.Integration.Placement.RegisteredOrderedSelection
import QG.Scalar.Integration.Experiments.RegisteredTableBounds
import QG.Scalar.Measurements.Laboratory.MarkedLaboratory

/-! The body assignment on the smaller laboratory chart. The late maps
fix the same two row copies on both the local and the mounted field. -/

noncomputable section

namespace QG.Scalar.Integration.Marked

open private orders_of_common_maps from QG.Scalar.Laboratory.NewtonBlockRegistration
open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields Scattering
open Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredEnergyOrigin (operating Probe Grants)
open RegisteredHead (OnStrips Mixed fieldPrefix)
open QG.Scalar.Measurements.Laboratory
open QG.Scalar.Geometry (CalibrationFit)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {N : ℕ} {τ : ℝ}
    {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (base c) QG.Scalar.Binding.radiusCalibration τ}
    (T : QG.Scalar.Binding.PrivateBinding.Table sched N)

/-- The fixed and moving projections are those of the original marked
table. The estimate before the dilation and the chronological estimate
use the same constant chosen before that table. -/
structure LaboratoryBinding (K : ℝ) (r : Registration c) : Prop where
  bind : r.F.binding = QG.Scalar.Binding.PrivateBinding.bind T
  fixed : ∀ v, r.F.occupied.map (T.fixed.fixed v) = T.fixed.fixed v ∧
    r.F.clockRotation.map (T.fixed.fixed v) = T.fixed.fixed v ∧
    r.F.emission.map (T.fixed.fixed v) = T.fixed.fixed v
  completion : ∃ M : Body.Assignment r.factors QG.Scalar.Binding.radiusCalibration,
    M.first = max 1024 N ∧ M.fixed = T.fixed.fixed ∧ M.moving = T.fixed.moving ∧
    Nonempty (Canonical.BindingRanges.Binding M) ∧ QG.Scalar.Binding.RapidFixedPriceGraph r.x M.fixed M.compressed
  floor : ∀ u y : completedHilbert.E, Graph ((base c).F.energy.power (23/15)) u y →
    Mixed c (T.fixed.fixed (r.F.binding.map.symm u)) (4*K*(4/c.mass)^(23/15 : ℝ)*‖y‖)
  split : ∀ l ≥ (1 : ℝ), ∀ v z : completedHilbert.E,
    Graph ((base c).F.energy.power (23/15)) v z →
    let u : completedHilbert.E := completedSectors.scaling l v
    let a : completedHilbert.E := r.F.binding.map.symm ((fieldPrefix r.F).symm u)
    let fixedHead : completedHilbert.E := T.fixed.fixed a
    let rest : completedHilbert.E :=
      r.F.emission.map.symm (r.F.occupied.map.symm (r.F.clockRotation.map (a - fixedHead)))
    r.x.J.symm u = fixedHead + rest ∧ Mixed c fixedHead (4*K*(4/c.mass)^(23/15 : ℝ)*‖z‖)

variable {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)

set_option backward.isDefEq.respectTransparency false in
/-- Install the actual binding before reading out the clock. Only the
unmoved identities and the two vacancy strips are needed from the
other factors. -/
theorem laboratory_binding {K Khead : ℝ} (hKhead : 1 ≤ Khead) (bounds : TableBounds T K Khead)
    {A : CollisionData} (S : RadialRegistration.Selection c A)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
      (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (b : PhysicalRadialBounds S.low U) (F : FactorFamily (elementaryBoundary c))
    (hp : F.particle = cal.particle) (hr : F.radial = RadialRegistration.factor S.core b)
    (hb : F.binding = QG.Scalar.Binding.PrivateBinding.bind T)
    (fixes : ∀ v, F.occupied.map (T.fixed.fixed v) = T.fixed.fixed v ∧
      F.clockRotation.map (T.fixed.fixed v) = T.fixed.fixed v ∧
      F.emission.map (T.fixed.fixed v) = T.fixed.fixed v)
    (place : OnStrips (base c) N F.placement.map) (regular : OnStrips (base c) N F.regular.map)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants) :
    let p := (registeredPlans F m k).1
    let o := operating S F ps G .final
    LaboratoryBinding T Khead (QG.Scalar.Measurements.Laboratory.registered D F p o) := by
  intro p o
  let X := finalCut F p o
  let f := registeredFactors F p o
  obtain ⟨R, _⟩ := (RegisteredOpeningColumns.calibratedAt S cal b F p
    (registeredPlans F m k).2 ps G hp hr).radial
  have bind : F.binding.map = (QG.Scalar.Binding.PrivateBinding.bind T).map := by rw [hb]
  have hV : OnStrips X N f.placement := place
  have hZ : OnStrips X N f.regular := regular
  have strips : OnStrips (base c) N (fieldPrefix F) := by
    unfold fieldPrefix
    rw [hp]
    exact RegisteredHead.calibrated_strips cal place regular
  refine ⟨hb, fixes, ?_, ?_, ?_⟩
  · obtain ⟨_, _, _, _, hM, binding, _, _, rapid, _⟩ :=
      restrictedBinding T F p o R bind fixes hV hZ D.positive D.chart
    refine ⟨_, ?_, ?_, ?_, ⟨binding⟩, rapid⟩
    · exact rfl
    · rw [hM]
      exact QG.Scalar.Binding.PrivateRegistered.same_fixed T F p o
    · rw [hM]
      exact QG.Scalar.Binding.PrivateRegistered.same_moving T F p o
  · intro u y hy
    rw [← QG.Scalar.Binding.PrivateRegistered.same_fixed T F p o]
    exact RegisteredHead.marked_floor T F p o R bind (fun v => (fixes v).1)
      (fun v => (fixes v).2.1) (fun v => (fixes v).2.2)
      hV.eventually hZ.eventually hKhead bounds.rows hy
  · intro l hl v y hy
    rw [← QG.Scalar.Binding.PrivateRegistered.same_fixed T F p o]
    exact RegisteredHead.marked_chronological T F p o R bind (fun v => (fixes v).1)
      (fun v => (fixes v).2.1) (fun v => (fixes v).2.2)
      hV.eventually hZ.eventually hKhead bounds.rows strips hl hy

private theorem laboratory_maps (F : FactorFamily (elementaryBoundary c))
    (clock : F.clockRotation.map = LinearIsometryEquiv.refl ℂ completedHilbert.E)
    (emission : F.emission.map = LinearIsometryEquiv.refl ℂ completedHilbert.E) :
    F.maps = F.stopMaps := by
  have rel : F.relative.map = LinearIsometryEquiv.refl ℂ completedHilbert.E := by
    change ((F.occupied.map.trans F.clockRotation.map).trans F.occupied.map.symm).trans
      F.emission.map.symm = _
    rw [clock, emission]
    apply LinearIsometryEquiv.ext
    intro v
    exact F.occupied.map.symm_apply_apply v
  have field : F.finalMap.map = F.stopped.map := by
    apply LinearIsometryEquiv.ext
    intro v
    have eq := F.relativeAction v
    rw [rel] at eq
    exact eq
  exact congrArg (fun A => Identification.mk A F.spectral.map) field

private theorem orders_through_equal_maps {b : ElementaryBoundary c}
    (hc : CutPowerCore b) {u v : Identification b.H}
    (hu : MapLaws b u) (hv : MapLaws b v)
    {a a' : Prescription c b.H}
    (x : Solution (hu.continuum hc) a) (y : Solution (hv.continuum hc) a')
    (h : u = v) (ha : a.identify = u) (ha' : a'.identify = v)
    (hb : a.boundary = a'.boundary) (orders : RegisteredCutOrders ⟨hu.continuum hc, a, x⟩) :
    RegisteredCutOrders ⟨hv.continuum hc, a', y⟩ := by
  subst v
  exact orders_of_common_maps (C := hu.continuum hc) (a := a) (b := a') (s := x) (t := y)
    (ha.trans ha'.symm) hb orders

/-- Before the clock and emission are mounted, the two independently
registered cuts have the same identification. Transfer the sharp
orders while retaining the two operating data. -/
theorem laboratory_stopped_orders (F : FactorFamily (elementaryBoundary c))
    (clock : F.clockRotation.map = LinearIsometryEquiv.refl ℂ completedHilbert.E)
    (emission : F.emission.map = LinearIsometryEquiv.refl ℂ completedHilbert.E)
    {axes : WeightedAxes} {m k : ℕ → ℕ}
    (p : CutPlan F.finalLaws axes m) (q : CutPlan F.stopLaws axes k)
    (o t : OperatingData completedHilbert) (orders : RegisteredCutOrders (D.final F p o)) :
    RegisteredCutOrders (D.stopped F q t) := by
  let x := D.final F p o
  let y := D.stopped F q t
  exact orders_through_equal_maps (cutPowerCore c) F.finalLaws F.stopLaws
    (a := x.θ) (a' := y.θ) x.Q y.Q (laboratory_maps F clock emission)
    (Eq.refl F.maps) (Eq.refl F.stopMaps) (Eq.refl (elementaryBoundary c).boundary) orders

end QG.Scalar.Integration.Marked
