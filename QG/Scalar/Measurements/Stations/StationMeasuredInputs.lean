import QG.Scalar.Integration.Experiments.RegisteredApertureWord
import QG.Scalar.Integration.Experiments.RegisteredApertureSigned
import QG.Scalar.Integration.Operations.RegisteredBaseClock
import QG.Scalar.Integration.Calibration.SelectedOrderedGate
import QG.Scalar.Laboratory.NewtonEscapeSensor
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitFourier
import QG.Scalar.Scattering.RegisteredBookPair
import QG.Scalar.Fields.Flight.Instruments.FlightMeasured

/-! The station inputs on a single signed laboratory registration. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields QG.Scalar.Laboratory Scattering
open ScalarModel.Paths QG.Scalar.Integration QG.Scalar.Integration.Marked
open Scattering.AnnularFrame Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation QG.Scalar.Measurements.Laboratory
open RegisteredSplitting RegisteredNearby RegisteredContinuation
open RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 5200000
set_option backward.isDefEq.respectTransparency false

open private momentum_shift_zero from QG.Scalar.Laboratory.NewtonEscapeSensor
open private pairSchedule from QG.Scalar.Scattering.RegisteredBookPair
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh

/-- Fix the measured station and binding before choosing the operating plans. -/
theorem stationMeasuredFamily (c : Constants) :
    ∃ (D : RegisteredSlab c 1 1 1) (A : CollisionData) (S : RadialRegistration.Selection c A)
      (P₁ P₂ : ℕ → JointPrice) (lab : QG.Scalar.Measurements.Laboratory.ElementaryPlan c P₁ P₂)
      (F : FactorFamily (elementaryBoundary c)) (τ : ℝ)
      (sched : QG.Scalar.Binding.PrivateSchedule.Schedule (base c) QG.Scalar.Binding.radiusCalibration τ)
      (N : ℕ) (T : QG.Scalar.Binding.PrivateBinding.Table sched N),
      ∃ K ≥ (17:ℝ), ∃ Khead ≥ (1:ℝ), TableBounds T K Khead ∧ RegisteredProductOrders F ∧
      ∀ (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
      let r := QG.Scalar.Measurements.Laboratory.registered D F (registeredPlans F m k).1 (operating S F ps G .final)
      let e := r.D.background r.F r.p r.o
      LaboratoryBinding T Khead r ∧
      Canonical.EinsteinLimit r.field e r.D.S ∧ Canonical.Radiation r.field e ∧
      QG.Scalar.Integration.Marked.MeasuredLaboratory r lab ∧ RegisteredCutOrders r.x ∧
      NewtonLowSquare r.factors completedSectors (Barriers.threshold c (r.D.e.bound * r.D.e.small)) ∧
      PathUpperCore r.x ∧
      ∀ U, Canonical.GoodFamily e U →
        QG.Scalar.Dynamics.Einstein.ExtractedMarks r.field e r.D.S r.factors completedSectors U := by
  obtain ⟨a, ha, application⟩ := eventually_aperture_word c
  obtain ⟨ℓ, hℓ, _, cost, _, _, _, _, collision, h₀, _, _, frozen, ordinary,
      _, _, _, visible, _, _, S₀, _, _, _, ready, rays, _, slow, _, _, slab⟩ :=
    signed_aperture_reference c pairSchedule (fun _ => 1) (fun _ => one_pos)
      (lt_min one_pos ha) _ application
  obtain ⟨D₀, select⟩ := slab (r₀ := 1) (cap := 1) (horizon := 1) one_pos one_pos one_pos
  let D := newtonKickSlab D₀ S₀.fit.region.a_pos
  obtain ⟨S, Z, Y, trial, _, _, _, _, _, _, _, _, _, _, _, same, small,
      _, _, hm, hh, layer, action, start, onsets, late, rotation, _, _, _, _, _, _, _, _,
      prior, pay, calibrate⟩ := select (fun j => (2:ℝ)^(-(j:ℝ))) (fun j => (2:ℝ)^(4*j))
        (fun _ => ⟨by positivity, le_rfl⟩) (fun _ => le_rfl)
  obtain ⟨_, under⟩ := le_min_iff.mp small
  have hσ : 0 < 4*c.hbar := mul_pos (by norm_num) c.quantum
  obtain ⟨cal, particle, dates⟩ :=
    calibrate (Real.sqrt_pos.mpr hσ) (Real.sq_sqrt hσ.le).symm.le
  obtain ⟨_, _, _, _, words⟩ :=
    ready rays D₀ collision S h₀ ordinary hm hh layer frozen action trial Y under slow start
      prior onsets late pay rotation cal particle
  rw [same] at words
  obtain ⟨sched, _⟩ := QG.Scalar.Binding.PrivateSchedule.exists_schedule (elementaryInputs c).witness
    QG.Scalar.Binding.radiusCalibration (τ := 1/2048) (by norm_num) le_rfl Nat.succ
  obtain ⟨K, hK, Khead, hHead, tables⟩ := eventually_tables c sched.width sched
  obtain ⟨N, ⟨T, bounds⟩, build⟩ := (tables.and words).exists
  let s := registeredBaseClock N registeredClockGrowth registeredClockGrowth
    registeredClockGrowth_slow registeredClockGrowth_slow registeredClockGrowth_aperture
  have gates (k : ℕ) (hk : s.floor ≤ k) :
      s.χ k = fun t => normalizedScheduleGate (t / r k) := selectedGate_eq_normalized s hk
  obtain ⟨first, _, starts, _, _, choose⟩ := (build hHead bounds s gates).exists
  have hFirst : 1 ≤ S.design.windows.stage (r first) := by
    have h := (starts first le_rfl).2
    omega
  let probes : List Label := [momentumPulse calibrationInner, momentumPulse calibrationOuter,
    configPulse calibrationScalar, ((-calibrationTensor,0),0)]
  let modes := probes.map fun z => newtonHitPosition (amplitude c.hbar z)
  obtain ⟨x, d', _, place⟩ := choose (fun _ => {v | v ∈ modes})
    (fun _ => (List.finite_toSet modes).isCompact) (fun j => 4+j)
    (fun j => ((2:ℝ)^j)⁻¹) (fun _ => by positivity)
  obtain ⟨space, flight⟩ := dates s
  let guard := (opening_square_space Y onsets S.design.g).choose
  let d := (x ⊔ space) ⊔ guard
  have hPlace : x ≤ d := le_sup_left.trans le_sup_left
  have hFlight : space ≤ d := le_sup_right.trans le_sup_left
  have hMarks : guard ≤ d := le_sup_right
  obtain ⟨_, word, P₁, P₂, lab, bins, I, _, _, _, _, _, frame⟩ :=
    place d d' hPlace le_rfl
  have compact : ∀ _ : ℕ, PrecompactUnitaryFamily
      (∅ : Set (Unitary completedHilbert completedHilbert)) := by
    intro _ v
    rw [image_empty]
    exact isCompact_empty.totallyBounded
  obtain ⟨U, hU, _, _, product, cuts⟩ :=
    frame (fun j => j+1) (fun _ => ∅) Nat.succ Nat.succ Nat.succ compact
  let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
  let V := I.trans (lab.factor bins)
  let binding := QG.Scalar.Binding.PrivateBinding.bind T
  let F := (calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) V).extend binding I I I
  refine ⟨D, _, S, P₁, P₂, lab, F, 1/2048, sched, N, T, K, hK, Khead, hHead, bounds, product, ?_⟩
  intro m k ps G r e
  let p := (registeredPlans F m k).1
  let o := operating S F ps G .final
  obtain ⟨_, _, _, labBinding, cut, measured, _, _, limits⟩ := cuts m k ps G
  have steps := flight word hFlight hU F p o rfl rfl
  obtain ⟨einstein, radiation⟩ := limits steps
  have hB := half_pos (mul_pos (mass_pos c) (radialDyad_pos visible))
  have upper : PathUpperCore (D.final F p o) :=
    pathUpperCore_selected_forward Q (le_max_left 1 _) word.bands.affine (half_pos hB)
      (fun v hv => (word.bands.low v hv).1) S cal (S.bounds U hU) Z
      (by decide) (by norm_num) F p o rfl rfl rfl
      (cut.orders.forward (1/2) (by norm_num)) (Barriers.threshold_pos c _) cut.low
  have marks := flight_measured_marks D S trial (by norm_num) onsets (eventually_atTop.2 ⟨_, pay⟩)
    rotation word hMarks hFirst hU cal (particle 1 zero_le_one)
    V binding I I I m k ps G steps
  exact ⟨labBinding, einstein, radiation, measured, cut.orders, cut.low, upper, marks⟩

/-- The measured station inputs for the two momentum probes. -/
theorem stationMeasuredInputs (c : Constants) :
    ∃ (r : QG.Scalar.Measurements.Laboratory.Registration c) (P₁ P₂ : ℕ → JointPrice)
        (lab : QG.Scalar.Measurements.Laboratory.ElementaryPlan c P₁ P₂),
      let e := r.D.background r.F r.p r.o
      Canonical.EinsteinLimit r.field e r.D.S ∧ Canonical.Radiation r.field e ∧
      QG.Scalar.Integration.Marked.MeasuredLaboratory r lab ∧ RegisteredProductOrders r.F ∧
      RegisteredCutOrders r.x ∧
      NewtonLowSquare r.factors completedSectors (Barriers.threshold c (r.D.e.bound * r.D.e.small)) ∧
      PathUpperCore r.x ∧
      ∀ U, Canonical.GoodFamily e U →
        QG.Scalar.Dynamics.Einstein.ExtractedMarks r.field e r.D.S r.factors completedSectors U := by
  obtain ⟨D, _, S, P₁, P₂, lab, F, _, _, _, _, _, _, _, _, _, product, family⟩ :=
    stationMeasuredFamily c
  let pulse (p : Test) : Probe := fun _ => ⟨momentumPulse p, momentum_shift_zero p⟩
  let ps : CalibrationFit → List Probe := fun _ => [pulse calibrationInner, pulse calibrationOuter]
  let requests : Grants := fun _ _ _ => False
  let p := (registeredPlans F Nat.succ (fun j => j+2)).1
  let o := operating S F ps requests .final
  obtain ⟨_, einstein, radiation, measured, orders, low, upper, marks⟩ :=
    family Nat.succ (fun j => j+2) ps requests
  exact ⟨QG.Scalar.Measurements.Laboratory.registered D F p o, P₁, P₂, lab, einstein, radiation,
    measured, product, orders, low, upper, marks⟩

end QG.Scalar.Measurements.Stations
