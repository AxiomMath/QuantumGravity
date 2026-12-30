import QG.Scalar.Fields.Newton.Angular.HighConeWidth
import QG.Scalar.Integration.Experiments.RegisteredApertureRays
import QG.Scalar.Integration.Experiments.RegisteredApertureTrial
import QG.Scalar.Laboratory.Newton.Densities.NewtonWindowRate
import QG.Scalar.Dynamics.Einstein.ApertureReference
import QG.Scalar.Dynamics.Einstein.ScheduledDelay
import QG.Scalar.Dynamics.Radiation.ThinShells.BroadThinShell
import QG.Scalar.Dynamics.Radiation.Counting.SharpScheduledStage
import QG.Scalar.Dynamics.Radiation.Counting.SharpTrueEnergy

/-! Choose the paid aperture, particle and entrance prices and both Newton
rows before the two upper delays. The exchange and the clock can then use
the same calibration and the same two distance floors. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering QG.Scalar.Laboratory
open Scattering.RadialRegistration (base)
open Scattering.ParticleCalibration RegisteredContinuation RegisteredNearby
open QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

/-- The price inside the signed comparison may depend on the chosen
scale and slow sequence. The other prices cover the two particle
directions, both spectral entrances, the thin interval and the exterior
on the selected tolerance. Use the same lower clock, field polar and
two physical Newton rows for every admissible pair of delays. -/
theorem priced_aperture_reference (c : Constants) (E : ScheduleInputs)
    (budget : ℕ → ℝ) (positive : ∀ j, 0 < budget j)
    (aCap : ℝ) (ha : 0 < aCap) (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    (old : ℝ → (ℕ → ℕ) → ℕ → ℝ) (price : ℕ → ℕ → ℝ)
    (test : ∀ {n}, WickVertexCubeFamily n → ℕ → ℕ → Prop)
    (ready : ∀ {n} (cube : WickVertexCubeFamily n),
      ∀ᶠ visible in atTop, ∀ᶠ j₀ in atTop, test cube visible j₀) :
    let widths := highConeFloor c
    let cost := einsteinEnergyStageCost c (sharpTrueEnergy_paid_particle c ℓ hℓ).choose
      rareReturn_scheduledClosing_stageThreshold
    ∃ entrance : ℕ → ℝ, RegisteredPaidEntry.PaidEntrance c ℓ hℓ entrance ∧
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
      S₀.blocks.a ≤ aCap ∧ ApertureTrial S₀.fit b widths 1 ∧
      Aperture.Angular S₀.design original.stages ∧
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
      S.blocks.a ≤ aCap ∧ S.blocks.a ≤ broadThinCap c ∧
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
    let signed := highSignedRate c 1 widths S.blocks.a b (old S.blocks.a b)
    let rate := highStageRate signed (broadThinJointCost widths price)
    WindowTests E (einsteinEnergyStageCost c entrance cost) S.design.windows S.blocks.trialPower ∧
      WindowTests E (newtonWindowCost cost rate) S.design.windows S.blocks.trialPower ∧
      (∀ᶠ j in atTop, signed j ≤ |rate j|) ∧
      (∀ᶠ j in atTop, broadThinCost b widths j ≤ |rate j|) ∧
      WindowTests E (newtonWindowCost cost (highStageRate signed price))
        S.design.windows S.blocks.trialPower ∧
      WindowTests E (newtonWindowCost cost (old S.blocks.a b)) S.design.windows S.blocks.trialPower ∧
      (∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
        rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) ∧
      ∀ σ : ℝ, 0 ≤ σ →
      ∃ cal : Calibration c S.design.windows S.fit.region.carrierStart σ
          S.blocks.trialPower (einsteinTable c ℓ hℓ),
      ∀ p ≥ (0:ℝ), PowerOrderOn (base c).F.energy cal.particle.map univ p p ∧
        PowerOrderOn (base c).F.energy cal.particle.map.symm univ p p := by
  intro widths cost
  have half : (1/2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  let rate (a : ℝ) (b : ℕ → ℕ) := highStageRate (highSignedRate c 1 widths a b (old a b))
    (broadThinJointCost widths price)
  obtain ⟨entry, paid, A, ρ, collision, h₀, _, sizes, _, _, frozen, ordinary,
      b, n, j₀, visible, cube, motion, S₀, Z₀, Y₀, ⟨tests, rays⟩, tends, slow, _, _, _,
      sizes₀, hOne, margin, mesh, high, _, _, _, _, _, _, layer, carrier, onsets, late,
      energy, windows, wick, rotation, calibrate, ⟨α, _, fit⟩, count, action, aperture,
      lower, chosen⟩ :=
    exists_aperture_reference c (1/2) 1 half one_pos budget positive 1 1 1 1 one_pos one_pos
      _ 1 (lt_min ha (broadThinCap_pos c)) one_pos (fun j i => ℓ (j+i)) E widths cost
      (fun a bits _ => rate a bits)
      (high_cone_floor c) ℓ hℓ half.1 half.1 half 1 1 16 16
      (fun C u v => test C u v ∧ ApertureRays c C u v)
      (fun C => ((ready C).and (eventually_aperture_rays c C)).mono fun _ h => h.1.and h.2)
  have charge := (collision.solution.preparation collision.adjustment).2.1
  obtain ⟨original, angular, band, curves, joint, signed, thin, regular, prior⟩ :=
    aperture_trial_prices S₀ aperture chosen one_pos tends (high_cone_floor c) hOne wick margin
      slow cost (old S₀.blocks.a b) price windows
  obtain ⟨small, thinCap⟩ := le_min_iff.mp sizes₀
  refine ⟨entry, paid, A, ρ, collision, h₀, sizes, charge, frozen, ordinary, b, n, j₀, visible,
    cube, motion, S₀, Z₀, Y₀, original, tests, rays, tends, slow, small, aperture, angular, ?_⟩
  intro delay R hd hR
  have hHigh := (le_max_left _ _).trans_lt high
  obtain ⟨S, trial, hMesh, hw, hDelay, hRange, scale, power, start, keep, region, profile,
      flat, polar, _, _, act, stages, agreement, angles, sameBand, sameCurves⟩ :=
    Scheduled.exists_delayed_trial S₀ original lower hHigh fit count action delay R hd hR
  obtain ⟨Z, Y, split, rows, rotate⟩ : ∃ (Z : RegisteredSplitting.Choice c cube 25 (1/2) j₀
      S.design.windows) (Y : NewtonRows Z visible S.fit.region.carrierStart (1/2) S.blocks.a),
      HEq Z Z₀ ∧ HEq Y Y₀ ∧ NewtonLocalRotation Z motion := by
    rw [start, hw, scale]
    exact ⟨Z₀, Y₀, HEq.rfl, HEq.rfl, rotation⟩
  have chosen' : S.fit.region.profiles = selectedAperture c S.blocks.a (fun j => b j) widths 1 := by
    rw [profile, scale]
    exact chosen
  refine ⟨S, Z, Y, trial, hDelay, hRange, hMesh, hw, scale, keep, region, flat, polar,
    split, rows, scale.le.trans small, scale.le.trans thinCap, ?_, ?_, ?_, act, ?_, ?_, ?_,
    rotate, stages, agreement, chosen', angles.mpr angular, sameBand.mpr band,
    sameCurves.mpr curves, ?_⟩
  · rw [hMesh]
    exact mesh
  · rw [hw, hMesh]
    exact hHigh
  · rw [hw]
    exact layer
  · rw [start]
    exact carrier
  · rw [hw]
    exact onsets
  · rw [hw, power]
    exact late
  intro signedRate jointRate
  have particle : WindowTests E cost S.design.windows S.blocks.trialPower := by
    rw [hw, power]
    exact (newton_window_rate joint).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hw, power]
  · unfold jointRate signedRate
    rw [hw, power, scale]
    exact joint
  · unfold jointRate signedRate
    rw [scale]
    exact signed
  · unfold jointRate signedRate
    rw [scale]
    exact thin
  · unfold signedRate
    rw [hw, power, scale]
    exact regular
  · rw [hw, power, scale]
    exact prior
  · exact fun u hu => (le_max_left _ _).trans (particle u hu).1
  intro σ hσ
  obtain ⟨cal⟩ : Nonempty (Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ)) := by
    rw [start, hw, power]
    exact calibrate σ
  exact ⟨cal, (sharpTrueEnergy_paid_particle c ℓ hℓ).choose_spec.2 σ hσ E
    rareReturn_scheduledClosing_stageThreshold particle cal⟩

end QG.Scalar.Integration.Marked
