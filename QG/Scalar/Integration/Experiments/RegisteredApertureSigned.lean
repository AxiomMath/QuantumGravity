import QG.Scalar.Integration.Experiments.RegisteredApertureSelection
import QG.Scalar.Dynamics.Einstein.ScheduledPrices

/-! Pay the signed histories at the same two indices and on the same
aperture as the Newton readings. Restrict the sourced chart once, before
either delay, and keep the near distance free to increase. -/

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

set_option backward.isDefEq.respectTransparency false in
/-- The visible and splitting tests may include the lower clock, the
Newton experiment and every later placement. The returned bound on the
near distance works for every choice of the remaining physical factors. -/
theorem signed_aperture_reference (c : Constants) (E : ScheduleInputs)
    (budget : ℕ → ℝ) (positive : ∀ j, 0 < budget j)
    {aCap : ℝ} (haCap : 0 < aCap)
    (test : ∀ {n}, WickVertexCubeFamily n → ℕ → ℕ → Prop)
    (ready : ∀ {n} (cube : WickVertexCubeFamily n),
      ∀ᶠ visible in atTop, ∀ᶠ j₀ in atTop, test cube visible j₀) :
    let widths := highConeFloor c
    ∃ (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j) (entry cost : ℕ → ℝ),
      (∀ j : ℕ, (j:ℝ)+1 ≤ ℓ j) ∧ RegisteredPaidEntry.PaidEntrance c ℓ hℓ entry ∧
    ∃ (A : CollisionData) (ρ : ℝ) (collision : SmoothMixedCollision c A ρ),
      A.adjust = 0 ∧ (∀ j, A.R j < budget j) ∧
      OrderedChargeEquation c (adjusted A collision.adjustment) ∧
      UpperFrozenReserve (packets (base c)) (adjusted A collision.adjustment) ∧
      (∀ {x : Realized c} (p : Packets x), LateOrdinaryRows p (adjusted A collision.adjustment)) ∧
    ∃ (b : ℕ → ℕ) (n j₀ visible : ℕ) (cube : WickVertexCubeFamily n)
      (motion : Bool → NewtonLocalGroup c)
      (S₀ : RadialRegistration.Selection c (adjusted A collision.adjustment))
      (Z₀ : RegisteredSplitting.Choice c cube 25 (1/2) j₀ S₀.design.windows)
      (Y₀ : NewtonRows Z₀ visible S₀.fit.region.carrierStart (1/2) S₀.blocks.a)
      (original : Aperture.Trial S₀.fit completedSectors b widths 1),
      test cube visible j₀ ∧ ApertureRays c cube visible j₀ ∧
      Tendsto b atTop atTop ∧ (∀ᶠ j in atTop, b j ≤ j) ∧
      ApertureTrial S₀.fit b widths 1 ∧ Aperture.Angular S₀.design original.stages ∧
    ∀ {r₀ cap horizon : ℝ}, 0 < r₀ → 0 < cap → 0 < horizon →
    ∃ D₀ : RegisteredSlab c r₀ cap horizon,
    let D := newtonKickSlab D₀ S₀.fit.region.a_pos
    ∀ delay R : ℕ → ℝ, (∀ j : ℕ, delay j ∈ Ioc (0 : ℝ) ((2 : ℝ)^(-(j : ℝ)))) →
      (∀ j : ℕ, (2 : ℝ)^(4*j) ≤ R j) →
    ∃ (S : RadialRegistration.Selection c (adjusted A collision.adjustment))
      (Z : RegisteredSplitting.Choice c cube 25 (1/2) j₀ S.design.windows)
      (Y : NewtonRows Z visible S.fit.region.carrierStart (1/2) S.blocks.a)
      (trial : Aperture.Trial S.fit completedSectors b widths 1),
      S.design.d = delay ∧ S.design.D = R ∧
      S.mesh = S₀.mesh ∧ S.design.windows = S₀.design.windows ∧
      S.blocks.a = S₀.blocks.a ∧ HEq S.low S₀.low ∧ HEq S.fit.region S₀.fit.region ∧
      S.fit.flat = S₀.fit.flat ∧ S.fit.map = S₀.fit.map ∧ HEq Z Z₀ ∧ HEq Y Y₀ ∧
      newtonKickSlab D₀ S.fit.region.a_pos = D ∧ S.blocks.a ≤ aCap ∧
      S.blocks.a ≤ openingScaleCap c ∧ S.blocks.a ≤ broadThinCap c ∧
      S.mesh.B < 1 ∧ S.mesh.B < S.design.windows.high ∧
      (2:ℝ)^(1+1 : ℕ) ≤ S.design.windows.high ∧ FittedFieldAction S.fit ∧
      (∀ e ≥ S.fit.region.carrierStart, c.mass * r visible / 2 < c.mass * e ∧
        (Real.log e)^3 / e ≤ 1) ∧
      TrialOnsets S.design.windows ∧ S.design.windows.stage (2^S.blocks.trialPower) < j₀ ∧
      NewtonLocalRotation Z motion ∧
      HEq trial.stages original.stages ∧ Scheduled.Agreement S₀ original S trial ∧
      S.fit.region.profiles = selectedAperture c S.blocks.a (fun j => b j) widths 1 ∧
      Aperture.Angular S.design trial.stages ∧
      Scheduled.Band S.design trial.stages completedSectors ∧
      Scheduled.Curves (b := b) S.design trial.stages ∧
      WindowTests E (einsteinEnergyStageCost c entry cost) S.design.windows S.blocks.trialPower ∧
      WindowTests E (newtonWindowCost cost (Scheduled.measuredRate c 1 widths
        (broadThinJointCost widths (orbitCalibrationCost c hℓ)) S.blocks.a b))
        S.design.windows S.blocks.trialPower ∧
      WindowTests E (newtonWindowCost cost (Scheduled.signedRate c 1 widths S.blocks.a b))
        S.design.windows S.blocks.trialPower ∧
      (∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
        rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) ∧
    ∀ {σ : ℝ}, 0 < σ → 4*c.hbar ≤ σ^2 →
    ∃ cal : Calibration c S.design.windows S.fit.region.carrierStart σ
        S.blocks.trialPower (einsteinTable c ℓ hℓ),
      (∀ p ≥ (0:ℝ), PowerOrderOn (base c).F.energy cal.particle.map univ p p ∧
        PowerOrderOn (base c).F.energy cal.particle.map.symm univ p p) ∧
    ∀ s : Schedule, ∃ space : ℕ → ℝ,
    ∀ {first : ℕ} {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
      (word : PhysicalWord S Y motion s first d d' shell), space ≤ d →
    ∀ {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
      (hU : U.fit = S.fit) {axes : WeightedAxes} {m : ℕ → ℕ}
      (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws axes m)
      (o : OperatingData completedHilbert),
      F.radial = RadialRegistration.factor S.core (S.bounds U hU) →
      F.particle.map = cal.particle.map →
      MeasuredSteps word D F p (RadialRegistration.operating S.core o) := by
  intro widths
  obtain ⟨a₀, ha₀, hOpen, ℓ, hw, steps⟩ := Scheduled.measured_delays c
  have hℓ : ∀ j, 0 < ℓ j := fun j => lt_of_lt_of_le (by positivity) (hw j)
  let cost := einsteinEnergyStageCost c (sharpTrueEnergy_paid_particle c ℓ hℓ).choose
    rareReturn_scheduledClosing_stageThreshold
  obtain ⟨entry, paid, A, ρ, collision, h₀, sizes, charge, frozen, ordinary,
      b, n, j₀, visible, cube, motion, S₀, Z₀, Y₀, original, ⟨tested, visit⟩, rays,
      tends, slow, small₀, originalTrial, angular₀, select⟩ :=
    priced_aperture_reference c E budget positive _ (lt_min haCap ha₀) ℓ hℓ
      (Scheduled.signedRate c 1 widths) (orbitCalibrationCost c hℓ) _
      (fun cube => (ready cube).mono fun _ h => h.and (steps cube))
  obtain ⟨r₁, hr₁, δ₁, hδ₁, τ₁, hτ₁, applyAt⟩ :=
    visit S₀ original (small₀.trans (min_le_right ..)) slow (.of_forall fun _ => le_rfl) angular₀
  refine ⟨ℓ, hℓ, entry, cost, hw, paid, A, ρ, collision, h₀, sizes, charge, frozen, ordinary,
    b, n, j₀, visible, cube, motion, S₀, Z₀, Y₀, original, tested, rays, tends, slow,
    originalTrial, angular₀, ?_⟩
  intro r₀ cap horizon hr₀ hcap hhorizon
  obtain ⟨inner⟩ := exists_registeredSlab c (lt_min hr₀ hr₁) (lt_min hcap hδ₁) (lt_min hhorizon hτ₁)
  let D₀ : RegisteredSlab c r₀ cap horizon :=
    { inner with
      radius_le := inner.radius_le.trans (min_le_left ..)
      size_le := inner.size_le.trans (min_le_left ..)
      time_le := inner.time_le.trans (min_le_left ..) }
  refine ⟨D₀, ?_⟩
  intro D delay R hd hR
  obtain ⟨S, Z, Y, trial, hd', hR', mesh, windows, scale, lower, region, flat, polar,
      split, rows, small, thin, hm, hh, hLayer, action, start, onsets, late, rotation,
      stages, agreement, chosen, angular, band, curves, energy, joint, _, _, _, prior,
      pay, calibrate⟩ := select delay R hd hR
  have same {x y : ℝ} (h : x = y) (hx : 0 < x) (hy : 0 < y) :
      newtonKickSlab D₀ hx = newtonKickSlab D₀ hy := by subst y; rfl
  have chart : newtonKickSlab D₀ S.fit.region.a_pos = D := same scale _ _
  obtain ⟨under, bound⟩ := le_min_iff.mp small
  refine ⟨S, Z, Y, trial, hd', hR', mesh, windows, scale, lower, region, flat, polar,
    split, rows, chart, under, bound.trans hOpen, thin, hm, hh, hLayer, action, start,
    onsets, late, rotation, stages, agreement, chosen, angular, band, curves, energy,
    joint, prior, pay, ?_⟩
  have dates := applyAt inner (min_le_right ..) (min_le_right ..) (min_le_right ..)
    S trial agreement angular Y (by norm_num) (fun _ => le_rfl) joint onsets
    (eventually_atTop.2 ⟨_, pay⟩) rotation
  intro σ hσ large
  obtain ⟨cal, particle⟩ := calibrate σ hσ.le
  refine ⟨cal, particle, ?_⟩
  intro s
  obtain ⟨space, flight⟩ := dates s
  refine ⟨space, ?_⟩
  intro first d d' shell word hd U hU axes m F p o hr hp
  rw [← chart]
  exact flight word hd (S.bounds U hU) hU hσ large cal F p o hr hp

end QG.Scalar.Integration.Marked
