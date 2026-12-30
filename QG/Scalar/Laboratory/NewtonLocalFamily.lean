import QG.Scalar.Integration.Operations.RegisteredBaseClock
import QG.Scalar.Laboratory.NewtonBindingBounds
import QG.Scalar.Laboratory.NewtonBindingTail
import QG.Scalar.Laboratory.NewtonExtendWord
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitFourier

/-! A local family for Theorem 7, with a genuine private table and
the two calibrated cuts. Its sole late action is the table binding.
The full five-factor case is treated by newton_extend_word. -/

noncomputable section

open Filter Set
open scoped Topology NNReal

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH ScalarModel.Paths Witness Boson QG.Approximation Fields QG.Scalar.Integration
open Scattering Scattering.ParticleCalibration
open RegisteredSplitting RegisteredSplitting.ColourSeries RegisteredNearby RegisteredContinuation
open Scattering.AnnularFrame
open RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit solveEinsteinFlow)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 4800000

/-- Use the rounded schedule at the marked floor and include the
calibration modes in both distance tests. The extension through
binding retains both waves and all readings uniformly in the two
plans, probe lists and availability relation. -/
theorem newton_local_family (c : Constants) {r₀ limit horizon : ℝ}
    (D₀ : RegisteredSlab c r₀ limit horizon) (inputs : ScheduleInputs) :
    ∃ (D : RegisteredSlab c r₀ limit horizon) (A : CollisionData)
      (S : RadialRegistration.Selection c A),
      D.e = D₀.e ∧ D.S = D₀.S ∧ OrderedChargeEquation c A ∧ FittedFieldAction S.fit ∧
    ∀ {τ : ℝ} (sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ),
    ∃ K ≥ (17 : ℝ), ∃ Khead ≥ (1 : ℝ),
    ∀ᶠ N : ℕ in atTop,
    ∃ T : QG.Scalar.Binding.PrivateBinding.Table sched N, Marked.TableBounds T K Khead ∧
    ∃ (Q : FactorMap (elementaryBoundary c)) (F : FactorFamily (elementaryBoundary c)),
      F.binding = QG.Scalar.Binding.PrivateBinding.bind T ∧
      (finalLateMap F).trans F.placement.map = F.binding.map ∧
      RadialRegistration.FieldTail Q F.placement F.binding F.clockRotation F.occupied F.emission ∧
    ∀ (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
    let p := (registeredPlans F m k).1
    let q := (registeredPlans F m k).2
    let o := operating S F ps G
    waveConclusion S F p q ps G ∧
    (D.final F p (o .final)).Q.cutoff.chart = (D.stopped F q (o .stopped)).Q.cutoff.chart ∧
    NewtonRegistration (D.field F p (o .final)) (D.factors F p (o .final))
      (D.background F p (o .final)) D.S completedSectors := by
  have half : (1/2:ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  obtain ⟨A, ρ, collision, _, _, _, _, _, charge, _, _, _, _, _, _, _, _, _, _, select⟩ :=
    newton_select_word c D₀ (1/2) 1 half one_pos (fun _ => 1) (fun _ => one_pos)
      1 1 1 1 one_pos one_pos one_pos 1 1 one_pos one_pos
      (fun j i => registeredClockGrowth (j+i)) inputs registeredClockGrowth registeredClockGrowth
      registeredClockGrowth_slow.1 registeredClockGrowth registeredClockGrowth_slow.2.2
      half.1 half.1 half 1 1 16 16
  obtain ⟨S, Z, Y, trial, _, _, _, hm, hh, hLayer, _, act, _, calibration, words⟩ :=
    select (fun j => (2:ℝ)^(-(j:ℝ))) (fun j => (2:ℝ)^(4*j))
      (fun _ => ⟨by positivity, le_rfl⟩) (fun _ => le_rfl)
  let D := newtonKickSlab D₀ S.fit.region.a_pos
  obtain ⟨cal⟩ := calibration 1
  refine ⟨D, adjusted A collision.adjustment, S, rfl, rfl, charge, act, ?_⟩
  intro τ sched
  obtain ⟨K, hK, Khead, hKhead, tables⟩ := Marked.eventually_tables c sched.width sched
  refine ⟨K, hK, Khead, hKhead, ?_⟩
  filter_upwards [tables, newton_binding_bounds c
    (Barriers.threshold_pos c (D.e.bound * D.e.small)).le] with N table bounds
  obtain ⟨T, hT⟩ := table
  refine ⟨T, hT, ?_⟩
  let s := registeredBaseClock N registeredClockGrowth registeredClockGrowth
    registeredClockGrowth_slow registeredClockGrowth_slow registeredClockGrowth_aperture
  obtain ⟨first, ⟨_, choose⟩, _⟩ := ((words s).and (eventually_ge_atTop N)).exists
  let probes : List Label := [momentumPulse calibrationInner, momentumPulse calibrationOuter,
    configPulse calibrationScalar, ((-calibrationTensor,0),0)]
  let modes := probes.map fun z => newtonHitPosition (amplitude c.hbar z)
  obtain ⟨d, d', _, place⟩ := choose (fun _ => {v | v ∈ modes})
    (fun _ => (List.finite_toSet modes).isCompact) (fun j => 4+j)
    (fun j => ((2:ℝ)^j)⁻¹) (fun _ => by positivity)
  obtain ⟨_, word, _, _, paid⟩ := place d d' le_rfl le_rfl
  let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
  obtain ⟨I, hI, tail⟩ := newton_binding_tail word T
  let bind := QG.Scalar.Binding.PrivateBinding.bind T
  have eq : (((I.map.trans I.map).trans I.map.symm).trans bind.map).trans I.map = bind.map := by
    rw [hI]
    exact LinearIsometryEquiv.ext fun _ => rfl
  have placement := bounds T
  rw [← show _ = (QG.Scalar.Binding.PrivateBinding.bind T).map from eq] at placement
  have compact₀ : ∀ _ : ℕ, PrecompactUnitaryFamily
      (∅ : Set (Unitary completedHilbert completedHilbert)) := by
    intro _ v
    rw [image_empty]
    exact isCompact_empty.totallyBounded
  obtain ⟨U, hU, _, _, _, _, _, every⟩ :=
    newton_extend_word D trial word paid cal I bind I I I tail.low placement
      (fun j => j+1) (fun _ => ∅) Nat.succ Nat.succ Nat.succ compact₀ hm hh 1 Nat.one_pos hLayer
  let F := RadialRegistration.family cal.particle (RadialRegistration.factor S.core (S.bounds U hU))
    (Z.regular Q) I bind I I I
  exact ⟨Q, F, rfl, eq, tail, every⟩

end QG.Scalar.Laboratory
