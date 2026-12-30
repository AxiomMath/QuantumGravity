import QG.Scalar.Integration.Experiments.RegisteredApertureSigned
import QG.Scalar.Integration.Experiments.RegisteredApertureWord

/-! The signed experiment at the actual laboratory exchange and
private binding. The chart precedes the delays and the same physical
word is tested against every later plan, probe and operating grant. -/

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

open scoped NNReal
open RegisteredSplitting.ColourSeries (nearBand_measurable speciesBand_measurable)

set_option backward.isDefEq.respectTransparency false in
/-- One angular aperture supplies the two history limits, scattering,
the installed laboratory, the tensor and the area experiment. The
schedules and compact position tests may be prescribed after the fit. -/
theorem exists_angular_laboratory (c : Constants) (E : ScheduleInputs)
    {aCap r₀ cap horizon : ℝ} (haCap : 0 < aCap)
    (hr₀ : 0 < r₀) (hcap : 0 < cap) (hhorizon : 0 < horizon) :
    ∃ (D : RegisteredSlab c r₀ cap horizon) (A : CollisionData)
      (S₀ : RadialRegistration.Selection c A) (b : ℕ → ℕ)
      (original : Aperture.Trial S₀.fit completedSectors b (highConeFloor c) 1)
      (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j),
    ∀ delay R : ℕ → ℝ, (∀ j : ℕ, delay j ∈ Ioc (0 : ℝ) ((2 : ℝ)^(-(j : ℝ)))) →
      (∀ j : ℕ, (2 : ℝ)^(4*j) ≤ R j) →
    ∃ (S : RadialRegistration.Selection c A)
      (trial : Aperture.Trial S.fit completedSectors b (highConeFloor c) 1),
      S.design.d = delay ∧ S.design.D = R ∧ S.blocks.a ≤ aCap ∧
      S.mesh = S₀.mesh ∧ S.design.windows = S₀.design.windows ∧ HEq S.low S₀.low ∧
      Scheduled.Agreement S₀ original S trial ∧ Aperture.Angular S.design trial.stages ∧
      Scheduled.Band S.design trial.stages completedSectors ∧
      Scheduled.Curves (b := b) S.design trial.stages ∧
    ∀ {σ : ℝ}, 0 < σ → 4*c.hbar ≤ σ^2 →
    ∃ cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ),
    ∀ᶠ N : ℕ in atTop,
    ∀ {τ : ℝ} {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (base c) QG.Scalar.Binding.radiusCalibration τ}
      {K Khead : ℝ} {T : QG.Scalar.Binding.PrivateBinding.Table sched N}, 1 ≤ Khead → TableBounds T K Khead →
    ∀ s : Schedule, (∀ k ≥ s.floor, s.χ k = fun t => normalizedScheduleGate (t / r k)) →
    ∀ modes : ℕ → Set HitLeg, (∀ j, IsCompact (modes j)) →
    ∀ (dim : ℕ → ℕ) (tol : ℕ → ℝ), (∀ j, 0 < tol j) →
    ∃ space species : ℕ → ℝ, (∀ j, r j ^ 1000 ≤ space j ∧ r j ^ 210 ≤ species j) ∧
    ∀ d d' : ℕ → ℝ, space ≤ d → species ≤ d' →
      (∀ j, Captures c (nearBand_measurable c j) (nearTest c S.design.g d j)
        (modes j) (dim j) (r j) (tol j) ∧
        Captures c (speciesBand_measurable c j) (speciesTest c S.design.g d' j)
          (modes j) (dim j) (r j) (tol j)) ∧
    ∃ (P₁ P₂ : ℕ → JointPrice) (lab : ElementaryPlan c P₁ P₂)
      (bins : ∀ j, lab.start ≤ j → Bins S.mesh j),
    ∀ (budget : ℕ → ℝ≥0) (extra : ℕ → Set (Unitary completedHilbert completedHilbert))
      (pieces stockSize length : ℕ → ℕ), (∀ i, PrecompactUnitaryFamily (extra i)) →
    ∃ (U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve))
      (hU : U.fit = S.fit) (F : FactorFamily (elementaryBoundary c)),
      U.fit.flat = trial.trial.joint ∧
      F.particle = cal.particle ∧ F.radial = RadialRegistration.factor S.core (S.bounds U hU) ∧
      F.placement.map = (lab.factor bins).map ∧ F.binding = QG.Scalar.Binding.PrivateBinding.bind T ∧
      FrameTests S budget (fun i => fieldUnits F ∪ extra i) pieces stockSize length σ
        (einsteinTable c ℓ hℓ) U 1 ∧ RegisteredProductOrders F ∧
    ∀ (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
      let p := (registeredPlans F m k).1
      let q := (registeredPlans F m k).2
      let o := operating S F ps G
      let r := QG.Scalar.Measurements.Laboratory.registered D F p (o .final)
      let y := D.stopped F q (o .stopped)
      let e := D.background F p (o .final)
      waveConclusion S F p q ps G ∧ r.x.Q.cutoff.chart = y.Q.cutoff.chart ∧ RegisteredCutOrders y ∧
      LaboratoryBinding T Khead r ∧ MeasuredLaboratory r lab ∧
      RelativeEnergy r.field ∧ Canonical.SharpReturns r.field e ∧
      LowClockLimits S.design.windows r.field e ∧ PhysicalShift r.field ∧
      (∀ s, FixedList s → ResponseCorePairs r.field s) ∧
      Canonical.EinsteinLimit r.field e D.S ∧ Canonical.Radiation r.field e ∧
      ∀ l > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ v w : completedHilbert.E,
        Graph (r.x.F.energy.power (23/15)) v w →
        r.x.F.energy.graphBound (23/15) (r.x.energyMap (r.x.F.scaling l v)) (C * ‖w‖) ∧
        y.F.energy.graphBound (23/15) (y.energyMap (y.F.scaling l v)) (C * ‖w‖) := by
  obtain ⟨a, ha, application⟩ := eventually_aperture_word c
  obtain ⟨ℓ, hℓ, entry, cost, _, paid, A, ρ, collision, h₀, _, _, frozen, ordinary,
      b, n, j₀, visible, cube, motion, S₀, Z₀, Y₀, original, ready, rays, _, slow, _, _, slab⟩ :=
    signed_aperture_reference c E (fun _ => 1) (fun _ => one_pos) (lt_min haCap ha) _ application
  obtain ⟨D₀, select⟩ := slab hr₀ hcap hhorizon
  let D := newtonKickSlab D₀ S₀.fit.region.a_pos
  refine ⟨D, _, S₀, b, original, ℓ, hℓ, ?_⟩
  intro delay R hd hR
  obtain ⟨S, Z, Y, trial, hd', hR', mesh, windows, _, lower, _, _, _, _, _, same, small,
      _, _, hm, hh, layer, action, start, onsets, late, rotation, _, agreement, _,
      angular, band, curves, energy, _, prior, pay, calibrate⟩ := select delay R hd hR
  obtain ⟨size, under⟩ := le_min_iff.mp small
  refine ⟨S, trial, hd', hR', size, mesh, windows, lower, agreement, angular, band, curves, ?_⟩
  intro σ hσ large
  obtain ⟨cal, particle, dates⟩ := calibrate hσ large
  obtain ⟨rows, shell, _, _, words⟩ :=
    ready rays D₀ collision S h₀ ordinary hm hh layer frozen action trial Y under slow start prior
      onsets late pay rotation cal particle
  rw [same] at words
  refine ⟨cal, ?_⟩
  filter_upwards [words] with N build
  intro τ sched K Khead T hHead bounds s gates modes compact dim tol ht
  obtain ⟨first, _, _, _, _, choose⟩ := (build hHead bounds s gates).exists
  obtain ⟨x, y, sizes, place⟩ := choose modes compact dim tol ht
  obtain ⟨space, flight⟩ := dates s
  refine ⟨x ⊔ space, y, fun j => ⟨(sizes j).1.trans (le_sup_left (b := space) j), (sizes j).2⟩, ?_⟩
  intro d d' hd hd'
  obtain ⟨capture, word, P₁, P₂, lab, bins, I, hI, _, _, _, _, frame⟩ :=
    place d d' (le_sup_left.trans hd) hd'
  refine ⟨fun j => ⟨(capture j).1, (capture j).2.1⟩, P₁, P₂, lab, bins, ?_⟩
  intro budget extra pieces stockSize length precompact
  obtain ⟨U, hU, flat, tests, product, cuts⟩ := frame budget extra pieces stockSize length precompact
  let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
  let V := I.trans (lab.factor bins)
  let F := (calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) V).extend
    (QG.Scalar.Binding.PrivateBinding.bind T) I I I
  refine ⟨U, hU, F, flat, rfl, rfl, ?_, rfl, tests, product, ?_⟩
  · change I.map.trans (lab.factor bins).map = _
    rw [hI]
    exact LinearIsometryEquiv.ext fun _ => rfl
  intro m k ps G p q o r y e
  obtain ⟨waves, chart, stopped, binding, cut, measured, relative, low, limits⟩ := cuts m k ps G
  have steps := flight word (le_sup_right.trans hd) hU F p (o .final) rfl rfl
  obtain ⟨einstein, radiation⟩ := limits steps
  exact ⟨waves, chart, stopped, binding, measured, relative, cut.sharp, low, cut.shift, cut.pairs,
    einstein, radiation, fun _ hl => paid S hσ.le E cost energy cal (S.bounds U hU) F p q ps G
      rfl rfl D hl⟩

end QG.Scalar.Integration.Marked
