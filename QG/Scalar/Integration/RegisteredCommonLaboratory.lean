import QG.Scalar.Integration.RegisteredAngularLaboratory
import QG.Scalar.Integration.Operations.RegisteredBaseClock
import QG.Scalar.Integration.Calibration.SelectedOrderedGate
import QG.Scalar.Laboratory.NewtonEscapeSensor
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitFourier
import QG.Scalar.Scattering.RegisteredBookPair

/-! Theorems 3–8 on one scalar field with the measured exchange.
The collision and the two spectral prices precede all operating data. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields QG.Scalar.Laboratory Scattering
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

open ScalarModel.Paths
open private momentum_shift_zero from QG.Scalar.Laboratory.NewtonEscapeSensor
open private pairSchedule from QG.Scalar.Scattering.RegisteredBookPair

/-- Use the two momentum probes and the sharp lower calibration width.
Keep the actual marked table and the laboratory with its fitted bins. -/
theorem exists_signed_laboratory (c : Constants) :
    ∃ (r : Registration c) (P₁ P₂ : ℕ → JointPrice) (lab : ElementaryPlan c P₁ P₂),
      let e := r.D.background r.F r.p r.o
      Canonical.EinsteinLimit r.field e r.D.S ∧ Canonical.Radiation r.field e ∧
      Canonical.SharpReturns r.field e ∧ RelativeEnergy r.field ∧
      MeasuredLaboratory r lab ∧ RegisteredProductOrders r.F ∧
    ∃ (τ : ℝ) (sched : QG.Scalar.Binding.PrivateSchedule.Schedule (base c) QG.Scalar.Binding.radiusCalibration τ)
      (N : ℕ) (T : QG.Scalar.Binding.PrivateBinding.Table sched N),
      ∃ K ≥ (17:ℝ), ∃ Khead ≥ (1:ℝ), TableBounds T K Khead ∧
        r.F.binding = QG.Scalar.Binding.PrivateBinding.bind T ∧ LaboratoryBinding T Khead r := by
  obtain ⟨D, _, _, _, _, _, _, select⟩ :=
    exists_angular_laboratory c pairSchedule one_pos one_pos one_pos one_pos
  obtain ⟨S, _, _, _, _, _, _, _, _, _, _, _, calibrate⟩ := select
    (fun j => (2:ℝ)^(-(j:ℝ))) (fun j => (2:ℝ)^(4*j))
    (fun _ => ⟨by positivity, le_rfl⟩) (fun _ => le_rfl)
  have hσ : 0 < 4*c.hbar := mul_pos (by norm_num) c.quantum
  obtain ⟨cal, words⟩ := calibrate (Real.sqrt_pos.mpr hσ) (Real.sq_sqrt hσ.le).symm.le
  obtain ⟨sched, _⟩ := QG.Scalar.Binding.PrivateSchedule.exists_schedule (elementaryInputs c).witness
    QG.Scalar.Binding.radiusCalibration (τ := 1/2048) (by norm_num) le_rfl Nat.succ
  obtain ⟨K, hK, Khead, hHead, tables⟩ := eventually_tables c sched.width sched
  obtain ⟨N, ⟨T, bounds⟩, build⟩ := (tables.and words).exists
  let s := registeredBaseClock N registeredClockGrowth registeredClockGrowth
    registeredClockGrowth_slow registeredClockGrowth_slow registeredClockGrowth_aperture
  have gates (k : ℕ) (hk : s.floor ≤ k) :
      s.χ k = fun t => normalizedScheduleGate (t / r k) := selectedGate_eq_normalized s hk
  let probes : List Label := [momentumPulse calibrationInner, momentumPulse calibrationOuter,
    configPulse calibrationScalar, ((-calibrationTensor,0),0)]
  let modes := probes.map fun z => newtonHitPosition (amplitude c.hbar z)
  obtain ⟨d, d', _, place⟩ := build hHead bounds s gates (fun _ => {v | v ∈ modes})
    (fun _ => (List.finite_toSet modes).isCompact) (fun j => 4+j)
    (fun j => ((2:ℝ)^j)⁻¹) (fun _ => by positivity)
  obtain ⟨_, P₁, P₂, lab, bins, frame⟩ := place d d' le_rfl le_rfl
  have compact : ∀ _ : ℕ, PrecompactUnitaryFamily
      (∅ : Set (Unitary completedHilbert completedHilbert)) := by
    intro _ v
    rw [image_empty]
    exact isCompact_empty.totallyBounded
  obtain ⟨_, _, F, _, _, _, _, bind, _, product, cuts⟩ :=
    frame (fun j => j+1) (fun _ => ∅) Nat.succ Nat.succ Nat.succ compact
  let pulse (p : Test) : Probe := fun _ => ⟨momentumPulse p, momentum_shift_zero p⟩
  let ps : CalibrationFit → List Probe := fun _ => [pulse calibrationInner, pulse calibrationOuter]
  let requests : Grants := fun _ _ _ => False
  let p := (registeredPlans F Nat.succ (fun j => j+2)).1
  let o := operating S F ps requests .final
  obtain ⟨_, _, _, binding, measured, relative, sharp, _, _, _, einstein, radiation, _⟩ :=
    cuts Nat.succ (fun j => j+2) ps requests
  exact ⟨QG.Scalar.Measurements.Laboratory.registered D F p o, P₁, P₂, lab, einstein, radiation, sharp, relative,
    measured, product, _, sched, N, T, K, hK, Khead, hHead, bounds, bind, binding⟩

/-- One continuum, assignment, background and tangent for the six
numbered conclusions at every pair of positive physical constants. -/
theorem theorems_three_to_eight (c : Constants) :
    ∃ (x : Realized c) (w : Field x) (f : Factors x) (e : Canonical.Background x)
      (S : History → Tangent),
      ScalarContinuum x ∧ Assigned x f ∧ Canonical.FactorBounds f ∧
      Canonical.EinsteinLimit w e S ∧ Canonical.Radiation w e ∧
      Canonical.RadialAssignment.Selected w f ∧ Canonical.Scattering w f ∧
      Canonical.ScatteringWith true w f ∧ Canonical.RadialGroup.RadialEnds f ∧
      Canonical.ExtraRotation.Principal f ∧ Canonical.Laboratory w ∧ MeasuredG w c.G ∧
      Canonical.signedTensor w ∧ Canonical.Entanglement w c.G ∧ Canonical.AreaSlope w e c.G := by
  obtain ⟨r, _, _, _, einstein, radiation, _, _, h, _⟩ := exists_signed_laboratory c
  exact ⟨r.x, r.field, r.factors, r.D.background r.F r.p r.o, r.D.S, h.newton.scalar,
    h.newton.assigned, h.newton.bounds, einstein, radiation, h.selected, h.scattering, h.book,
    h.ends, h.principal, h.laboratory, h.measured, h.tensor, h.newton.entangled, h.area⟩

end QG.Scalar.Integration.Marked
