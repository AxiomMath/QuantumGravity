import QG.Scalar.Integration.Operations.RegisteredBaseClock
import QG.Scalar.Laboratory.NewtonBindingBounds
import QG.Scalar.Laboratory.NewtonBindingTail
import QG.Scalar.Laboratory.NewtonExtendWord
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitFourier
import QG.Scalar.Measurements.Laboratory.BindingFixed
import QG.Scalar.Measurements.Laboratory.BindingJointGrowth
import QG.Scalar.Measurements.Laboratory.FittedPlan
import QG.Scalar.Measurements.Laboratory.MarkedLaboratory
import QG.Scalar.Measurements.Laboratory.MotionEscape
import QG.Scalar.Measurements.Laboratory.MotionNewton

/-! A calibrated scalar law with the whole laboratory installed. The
binding acts first, followed by the exchange into the reserved kinetic
cells. Both factors enter the tests choosing the upper frame. -/

noncomputable section

open Filter Set
open scoped NNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.BH ScalarModel.Paths Witness Boson Fields QG.Scalar.Integration QG.Scalar.Laboratory
open Scattering Scattering.ParticleCalibration Scattering.AnnularFrame
open Scattering.RadialRegistration (base)
open RegisteredSplitting RegisteredNearby RegisteredContinuation
open RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- The schedule, signed field, calendar and physical exchange precede
the two cut plans, calibration probes and availability relation. -/
theorem laboratory_family (c : Constants) {r₀ limit horizon : ℝ}
    (D₀ : RegisteredSlab c r₀ limit horizon) (inputs : ScheduleInputs) :
    ∃ (D : RegisteredSlab c r₀ limit horizon) (A : CollisionData)
      (S : RadialRegistration.Selection c A),
      D.e = D₀.e ∧ D.S = D₀.S ∧ OrderedChargeEquation c A ∧ FittedFieldAction S.fit ∧
    ∀ {τ : ℝ} (sched : QG.Scalar.Binding.PrivateSchedule.Schedule (base c) QG.Scalar.Binding.radiusCalibration τ),
    ∀ᶠ N : ℕ in atTop,
    ∃ (T : QG.Scalar.Binding.PrivateBinding.Table sched N) (Q : FactorMap (elementaryBoundary c))
      (F : FactorFamily (elementaryBoundary c)) (P₁ P₂ : ℕ → JointPrice)
      (lab : ElementaryPlan c P₁ P₂) (bins : ∀ j, lab.start ≤ j → Bins S.mesh j),
      F.binding = QG.Scalar.Binding.PrivateBinding.bind T ∧ F.placement.map = (lab.factor bins).map ∧
      RadialRegistration.FieldTail Q F.placement F.binding F.clockRotation F.occupied F.emission ∧
    ∀ (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
    let p := (registeredPlans F m k).1
    let q := (registeredPlans F m k).2
    let o := operating S F ps G
    waveConclusion S F p q ps G ∧
    (D.final F p (o .final)).Q.cutoff.chart = (D.stopped F q (o .stopped)).Q.cutoff.chart ∧
    NewtonRegistration (D.field F p (o .final)) (D.factors F p (o .final))
      (D.background F p (o .final)) D.S completedSectors ∧
    lab.Installed (registered D F p (o .final)) := by
  -- Price the frozen-count slices before selecting the collision.
  obtain ⟨budget, _, positive, _, reserve⟩ :=
    exists_upperFrozenReserve (fun _ => 1) (fun _ => one_pos)
  have half : (1/2:ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  obtain ⟨A, ρ, collision, _, _, cost, _, _, charge, _, _, _, _, _, _, _, _, _, _, select⟩ :=
    newton_select_word c D₀ (1/2) 1 half one_pos budget positive
      1 1 1 1 one_pos one_pos one_pos 1 1 one_pos one_pos
      (fun j i => registeredClockGrowth (j+i)) inputs registeredClockGrowth registeredClockGrowth
      registeredClockGrowth_slow.1 registeredClockGrowth registeredClockGrowth_slow.2.2
      half.1 half.1 half 1 1 16 16
  have frozen := reserve (adjusted A collision.adjustment) (fun j => (cost j).le) (packets (base c))
  obtain ⟨S, Z, Y, trial, _, _, _, hm, hh, hLayer, _, act, _, calibration, words⟩ :=
    select (fun j => (2:ℝ)^(-(j:ℝ))) (fun j => (2:ℝ)^(4*j))
      (fun _ => ⟨by positivity, le_rfl⟩) (fun _ => le_rfl)
  let D := newtonKickSlab D₀ S.fit.region.a_pos
  let J₀ := Barriers.threshold c (D.e.bound * D.e.small)
  have hJ : 0 ≤ J₀ := (Barriers.threshold_pos c _).le
  obtain ⟨cal⟩ := calibration 1
  refine ⟨D, adjusted A collision.adjustment, S, rfl, rfl, charge, act, ?_⟩
  intro τ sched
  obtain ⟨_, _, _, _, tables⟩ := Marked.eventually_tables c sched.width sched
  filter_upwards [tables, newton_binding_bounds c hJ, eventually_binding_fixed c]
    with N table bounds fixed
  obtain ⟨T, _⟩ := table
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
  have joint : JointOrders (base c).F I.map := by
    have cancel : Q.map.trans Q.map.symm = I.map := Q.map.self_trans_symm.trans hI.symm
    rw [← cancel]
    exact word.joint.compose word.joint.inverse
  -- The size of the Newton reserve is fixed independently of the calendar.
  obtain ⟨P₁, P₂, lab, bins, square, plan⟩ :=
    fitted_plan collision S hm hh Nat.one_pos hLayer frozen Z Q I word.joint joint
      (Real.sqrt (J₀/2)) (Real.sqrt_nonneg _)
  let V := I.trans (lab.factor bins)
  let bind := QG.Scalar.Binding.PrivateBinding.bind T
  have late : ((I.map.trans I.map).trans I.map.symm).trans bind.map = bind.map := by
    rw [hI]
    exact LinearIsometryEquiv.ext fun _ => rfl
  have old : (((I.map.trans I.map).trans I.map.symm).trans bind.map).trans I.map = bind.map := by
    rw [late, hI]
    exact LinearIsometryEquiv.ext fun _ => rfl
  have before := bounds T
  rw [← show _ = (QG.Scalar.Binding.PrivateBinding.bind T).map from old] at before
  have placement := lab.motion_newton bins hJ before square
  have compact : ∀ _ : ℕ, PrecompactUnitaryFamily
      (∅ : Set (Unitary completedHilbert completedHilbert)) := by
    intro _ v
    rw [image_empty]
    exact isCompact_empty.totallyBounded
  obtain ⟨U, hU, _, _, _, _, _, every⟩ :=
    newton_extend_word D trial word paid cal V bind I I I tail.low placement
      (fun j => j+1) (fun _ => ∅) Nat.succ Nat.succ Nat.succ compact hm hh 1 Nat.one_pos hLayer
  let W := RadialRegistration.factor S.core (S.bounds U hU)
  let F := RadialRegistration.family cal.particle W (Z.regular Q) V bind I I I
  have placed : V.map = (lab.factor bins).map :=
    LinearIsometryEquiv.ext fun v => congrArg (lab.factor bins).map (DFunLike.congr_fun hI v)
  have transport : RadialRegistration.FieldTail Q V bind I I I := by
    have escape := tail.escape.trans
      (FieldCutEscape.of_displacement (U := lab.motion bins) (lab.motion_escape bins))
    rw [← LinearIsometryEquiv.trans_assoc] at escape
    refine ⟨tail.low, ?_, tail.outer, escape, tail.free, tail.split⟩
    intro v hv
    have he : QG.Scalar.Binding.BindingChainAssembly.lowNumber (base c) v = v := by
      unfold QG.Scalar.Binding.BindingChainAssembly.lowNumber
      simpa only [finiteCount, Nat.cast_ofNat] using hv
    exact (congrArg (lab.motion bins) ((tail.place v hv).trans he.symm)).trans
      ((lab.motion_low bins v).trans he)
  refine ⟨T, Q, F, P₁, P₂, lab, bins, rfl, placed, transport, ?_⟩
  intro m k ps G p q o
  obtain ⟨waves, chart, newton⟩ := every m k ps G
  let r := registered D F p (o .final)
  have growth := binding_joint_growth T
  rw [← show finalLateMap F = (QG.Scalar.Binding.PrivateBinding.bind T).map from late] at growth
  have leave : ∀ᶠ j in atTop, ∀ v, I.map (lab.cut j v) = lab.cut j v :=
    .of_forall fun j v => DFunLike.congr_fun hI (lab.cut j v)
  refine ⟨waves, chart, newton, newton.orders,
    plan U hU lab r (lab.motion bins) (lab.motion_swap bins) rfl rfl growth.1 growth.2,
    lab.motion_fit bins r I.map ((Z.regular Q).map.trans W.map) rfl rfl leave
      (selected_cells S (S.bounds U hU) Z Q word.bands), fixed T lab r rfl hI hI hI⟩

end QG.Scalar.Measurements.Laboratory
