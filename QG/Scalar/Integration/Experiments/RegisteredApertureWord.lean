import QG.Scalar.Integration.Experiments.RegisteredApertureKicks
import QG.Scalar.Integration.Experiments.RegisteredApertureMotion
import QG.Scalar.Integration.Experiments.RegisteredApertureRays
import QG.Scalar.Integration.Experiments.RegisteredApertureReadings
import QG.Scalar.Integration.Experiments.RegisteredApertureTerminal

/-! The laboratory and the Newton experiment on the same paid
aperture as the Einstein and closing-list comparisons. -/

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
/-- Choose both distance floors after the table and clock. The ordinary
test spaces and the orbit price may enlarge these floors. One physical
word then gives the measured value, tensor sign, path experiment and
area on the same field as the two signed clock comparisons. -/
theorem eventually_aperture_word (c : Constants) :
    ∃ a₀ > (0:ℝ), ∀ {n : ℕ} (cube : WickVertexCubeFamily n),
    ∀ᶠ visible : ℕ in atTop, ∀ᶠ j₀ : ℕ in atTop,
      ApertureRays c cube visible j₀ →
    ∀ {r₀ cap horizon : ℝ} (D₀ : RegisteredSlab c r₀ cap horizon)
      {A : CollisionData} {ρ : ℝ} (collision : SmoothMixedCollision c A ρ)
      (S : RadialRegistration.Selection c (adjusted A collision.adjustment)),
      A.adjust = 0 →
      (∀ {x : Realized c} (p : Packets x), LateOrdinaryRows p (adjusted A collision.adjustment)) →
      S.mesh.B < 1 → S.mesh.B < S.design.windows.high →
      (2:ℝ)^(1+1 : ℕ) ≤ S.design.windows.high →
      UpperFrozenReserve (packets (base c)) (adjusted A collision.adjustment) →
      FittedFieldAction S.fit →
    ∀ {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
      (trial : Aperture.Trial S.fit completedSectors b widths C)
      {Z : RegisteredSplitting.Choice c cube 25 (1/2) j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart (1/2) S.blocks.a),
      S.blocks.a ≤ a₀ → (∀ᶠ j in atTop, b j ≤ j) →
      (∀ e ≥ S.fit.region.carrierStart, c.mass * r visible / 2 < c.mass * e ∧
        (Real.log e)^3 / e ≤ 1) →
    ∀ {E : ScheduleInputs} {cost : ℕ → ℝ},
      WindowTests E (newtonWindowCost cost (Scheduled.signedRate c C widths S.blocks.a b))
        S.design.windows S.blocks.trialPower →
      TrialOnsets S.design.windows → S.design.windows.stage (2^S.blocks.trialPower) < j₀ →
      (∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
        rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) →
    ∀ {motion : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z motion →
    ∀ {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
      (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
        S.blocks.trialPower (einsteinTable c ℓ hℓ)),
      (∀ p ≥ (0:ℝ), PowerOrderOn (base c).F.energy cal.particle.map univ p p ∧
        PowerOrderOn (base c).F.energy cal.particle.map.symm univ p p) →
    let D := newtonKickSlab D₀ S.fit.region.a_pos
    ∃ (R : ShiftRows c) (shell : ℕ → Op completedHilbert), R.Enclosed ∧
      (∀ᶠ k in atTop, SlowPhysical cube c (lateShear c).cut k (shell k)) ∧
    ∀ᶠ N : ℕ in atTop,
    ∀ {τ : ℝ} {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (base c) QG.Scalar.Binding.radiusCalibration τ}
      {K Khead : ℝ} {T : QG.Scalar.Binding.PrivateBinding.Table sched N}, 1 ≤ Khead → TableBounds T K Khead →
    ∀ s : Schedule, (∀ k ≥ s.floor, s.χ k = fun t => normalizedScheduleGate (t / r k)) →
    ∀ᶠ first : ℕ in atTop, N ≤ first ∧
      (∀ j ≥ first, r visible < r j / 128 ∧ j₀ + 2 ≤ S.design.windows.stage (r j)) ∧
    ∃ w : ℕ → ℝ, (∀ j, 0 < w j ∧ w j ≤ (r j ^ 500)⁻¹) ∧
    ∀ modes : ℕ → Set HitLeg, (∀ j, IsCompact (modes j)) →
    ∀ (dim : ℕ → ℕ) (tol : ℕ → ℝ), (∀ j, 0 < tol j) →
    ∃ space species : ℕ → ℝ, (∀ j, r j ^ 1000 ≤ space j ∧ r j ^ 210 ≤ species j) ∧
    ∀ d d' : ℕ → ℝ, space ≤ d → species ≤ d' →
      (∀ j, Captures c (nearBand_measurable c j) (nearTest c S.design.g d j)
        (modes j) (dim j) (r j) (tol j) ∧
        Captures c (speciesBand_measurable c j) (speciesTest c S.design.g d' j)
          (modes j) (dim j) (r j) (tol j) ∧
        NewtonPositionTransfer c j (nearTest c S.design.g d j) (w j)) ∧
    ∃ (word : PhysicalWord S Y motion s first d d' shell)
      (P₁ P₂ : ℕ → JointPrice) (lab : ElementaryPlan c P₁ P₂)
      (bins : ∀ j, lab.start ≤ j → Bins S.mesh j) (I : FactorMap (elementaryBoundary c)),
    let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
    let V := I.trans (lab.factor bins)
    let bind := QG.Scalar.Binding.PrivateBinding.bind T
    I.map = LinearIsometryEquiv.refl ℂ completedHilbert.E ∧
    Ultrasoft Q ∧
    NewtonProfileArcs c s visible (fun j => S.design.windows.stage (r j))
      Y.K (Y.A true) (nearTest c S.design.g d) ∧
    ApertureReadings D trial word ∧ RadialRegistration.FieldTail Q V bind I I I ∧
    ∀ (budget : ℕ → ℝ≥0) (extra : ℕ → Set (Unitary completedHilbert completedHilbert))
      (pieces stockSize length : ℕ → ℕ), (∀ i, PrecompactUnitaryFamily (extra i)) →
    ∃ U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve),
    ∃ hU : U.fit = S.fit,
    let F := (calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) V).extend bind I I I
    U.fit.flat = trial.trial.joint ∧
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
      LaboratoryBinding T Khead r ∧ ExchangedCut r R lab ∧ MeasuredLaboratory r lab ∧
      RelativeEnergy r.field ∧ LowClockLimits S.design.windows r.field e ∧
      (MeasuredSteps word D F p (o .final) → Canonical.EinsteinLimit r.field e D.S ∧
        Canonical.Radiation r.field e) := by
  obtain ⟨a, ha, terminal⟩ := aperture_terminal c
  refine ⟨min a (openingScaleCap c), lt_min ha (openingScaleCap_pos c), ?_⟩
  intro n cube
  filter_upwards [terminal cube, aperture_kicks c cube, eventually_aperture_motion c cube]
    with visible stops launch movement
  filter_upwards [stops, launch, movement] with j₀ finish kick approach
  intro rays r₀ cap horizon D₀ A ρ collision S h₀ prices hm hh hLayer frozen action b widths C
    trial Z Y small slow start E cost windows onsets late pay motion rotation σ ℓ hℓ cal particle D
  obtain ⟨shell, physical, positions⟩ := rays
  obtain ⟨R, hR, exchange⟩ := eventually_priced_exchange D collision S h₀ prices hm hh hLayer
    frozen action Y cal particle
  obtain ⟨hTrial, hOpen⟩ := le_min_iff.mp small
  have half : (0:ℝ) < 1/2 := by norm_num
  refine ⟨R, shell, hR, physical, ?_⟩
  filter_upwards [exchange] with N install
  intro τ sched K Khead T hHead bounds s normalized
  filter_upwards [positions S Y rotation onsets start s,
    finish D S trial Y half.le half hTrial slow windows rotation s,
    kick D₀ S trial Y half windows rotation s,
    approach D₀ S trial Y half hOpen windows onsets late pay rotation s normalized,
    eventually_ge_atTop N] with first place read openKick pricesAt hFirst
  obtain ⟨starts, w, hw, choose⟩ := place
  refine ⟨hFirst, starts, w, hw, ?_⟩
  intro modes compact dim tol ht
  obtain ⟨x, y, sizes, put⟩ := choose modes compact dim tol ht
  obtain ⟨space, species, hx, hy, limits⟩ := pricesAt x y
  refine ⟨space, species, fun j => ⟨(sizes j).1.trans (hx j), (sizes j).2.trans (hy j)⟩, ?_⟩
  intro d d' hd hd'
  obtain ⟨capture, word, soft, arcs, _, _, shift, priced⟩ := put d d' (hx.trans hd) (hy.trans hd')
  obtain ⟨P₁, P₂, lab, bins, I, hI, tail, frame⟩ := install hHead bounds word shift (priced R hR)
  refine ⟨capture, word, P₁, P₂, lab, bins, I, ?_⟩
  intro Q V bind
  have dates : ApertureReadings D trial word := by
    intro σ' table cal' U hU F hp hr hz axes m p o orders low
    obtain ⟨flat, readings⟩ :=
      read word arcs cal' (S.bounds U hU) hU F hp hr hz p o orders low
    exact ⟨flat, openKick word arcs (S.bounds U hU) hU F hr hz p o orders low, readings⟩
  refine ⟨hI, soft, arcs, dates, tail, ?_⟩
  intro budget extra pieces stockSize length precompact
  obtain ⟨U, hU, tests, product, every⟩ := frame budget extra pieces stockSize length precompact
  refine ⟨U, hU, ?_⟩
  intro F
  refine ⟨by rw [hU, trial.resolution], tests, product, ?_⟩
  intro m k ps G p q o r y e
  obtain ⟨waves, chart, stopped, binding, cut⟩ := every m k ps G
  obtain ⟨_, kicks, readings⟩ := dates cal hU F rfl rfl rfl p (o .final) cut.orders cut.low
  exact ⟨waves, chart, stopped, binding, cut, cut.measured kicks readings,
    limits word hd hd' hU cal particle V bind I I I tail m k ps G hR cut⟩

end QG.Scalar.Integration.Marked
