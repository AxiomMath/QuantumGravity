import QG.Scalar.Dynamics.Einstein.ApertureReference
import QG.Scalar.Dynamics.Radiation.ClosingListRadiationReady
import QG.Scalar.Integration.Experiments.RegisteredNewtonRays

/-! Select the calibrated Newton rows and the radiation word on the same aperture. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields QG.Scalar.Integration QG.Scalar.Laboratory Scattering Scattering.ParticleCalibration
open RegisteredSplitting RegisteredSplitting.ColourSeries RegisteredNearby RegisteredContinuation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

theorem exists_aperture_word (c : Constants) (aCap : ℝ) (ha : 0 < aCap)
    (E : ScheduleInputs) (widths cost : ℕ → ℝ)
    (rate : ℝ → (ℕ → ℕ) → Canonical.CellRegion.Profiles → ℕ → ℝ)
    (hL : Tendsto widths atTop atTop) (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    (paid : ∀ j, rareReturn_scheduledClosing_stageThreshold j ≤ cost j) :
    ∃ (A : CollisionData) (ρ : ℝ) (collision : SmoothMixedCollision c A ρ)
      (bits : ℕ → ℕ) (n j₀ visible : ℕ) (cube : WickVertexCubeFamily n)
      (motion : Bool → NewtonLocalGroup c) (shell : ℕ → Op completedHilbert)
      (S : RadialRegistration.Selection c (adjusted A collision.adjustment))
      (Z : RegisteredSplitting.Choice c cube 25 (1/2) j₀ S.design.windows)
      (Y : NewtonRows Z visible S.fit.region.carrierStart (1/2) S.blocks.a)
      (_cal : Calibration c S.design.windows S.fit.region.carrierStart 1
        S.blocks.trialPower (einsteinTable c ℓ hℓ))
      (onsets : TrialOnsets S.design.windows),
      S.blocks.a ≤ aCap ∧ S.mesh.B < 1 ∧ S.mesh.B < S.design.windows.high ∧
      (2:ℝ)^(1+1 : ℕ) ≤ S.design.windows.high ∧ Tendsto bits atTop atTop ∧
      newtonOpeningBudget c * Real.sqrt S.blocks.a ≤ min 1 (c.mass^3/230400) ∧
      FittedFieldAction S.fit ∧ Einstein.ApertureTrial S.fit bits widths 1 ∧
      S.fit.region.profiles = Einstein.selectedAperture c S.blocks.a (fun j => bits j) widths 1 ∧
      (∀ᶠ r in atTop, newtonWickCost c S.blocks.a (fun j => bits j) widths
        (S.design.windows.stage r) ≤ r) ∧
      (∀ᶠ j in atTop, bits j ≤ j) ∧
      WindowTests E (newtonWindowCost cost (rate S.blocks.a bits S.fit.region.profiles))
        S.design.windows S.blocks.trialPower ∧
      S.design.windows.stage (2^S.blocks.trialPower) < j₀ ∧ NewtonLocalRotation Z motion ∧
      ∀ s : Schedule, ∀ᶠ first : ℕ in atTop, ∃ (d d' : ℕ → ℝ)
        (word : PhysicalWord S Y motion s first d d' shell), RadiationWordPrices S word onsets := by
  have half : (1/2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  let test {n : ℕ} (cube : WickVertexCubeFamily n) (visible j₀ : ℕ) : Prop :=
    ∃ shell : ℕ → Op completedHilbert,
      ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
        {Z : RegisteredSplitting.Choice c cube 25 (1/2) j₀ S.design.windows}
        (Y : NewtonRows Z visible S.fit.region.carrierStart (1/2) S.blocks.a)
        {motion : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z motion →
      ∀ onsets : TrialOnsets S.design.windows,
        (∀ e ≥ S.fit.region.carrierStart, c.mass * r visible / 2 < c.mass * e ∧
          (Real.log e)^3 / e ≤ 1) →
        (∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l) →
      ∀ s : Schedule, ∀ᶠ first : ℕ in atTop, ∃ (d d' : ℕ → ℝ)
        (word : PhysicalWord S Y motion s first d d' shell), RadiationWordPrices S word onsets
  have ready {n : ℕ} (cube : WickVertexCubeFamily n) :
      ∀ᶠ visible in atTop, ∀ᶠ j₀ in atTop, test cube visible j₀ := by
    obtain ⟨shell, _, rays⟩ := physical_rays c cube
    filter_upwards [rays, eventually_radiation_ready c cube] with visible positions radiation
    filter_upwards [radiation] with j₀ radiationAt
    refine ⟨shell, ?_⟩
    intro A S Z Y motion rotation onsets carrier hStage s
    filter_upwards [positions S Y rotation s onsets carrier,
      radiationAt S Y half.1 onsets rotation hStage] with first position detector
    obtain ⟨_, _, _, _, chooseWord⟩ := position
    obtain ⟨space, species, _, placeWord⟩ := chooseWord (fun _ => ∅) (fun _ => isCompact_empty)
      (fun j => 4+j) (fun j => ((2 : ℝ)^j)⁻¹) (fun _ => by positivity)
    obtain ⟨floor, speciesFloor, hSpace, hSpecies, hPrices⟩ := detector s space species
    obtain ⟨_, ⟨word⟩⟩ := placeWord floor speciesFloor hSpace hSpecies
    exact ⟨floor, speciesFloor, word, hPrices word le_rfl le_rfl⟩
  obtain ⟨_, _, A, ρ, collision, _, _, _, _, _, _, _, bits, n, j₀, visible, cube,
    motion, S, Z, Y, tested, tends, slow, _, _, _, strength, _, margin, mesh, high, _, _, _, _, _, _,
    layer, carrier, onsets, index, _, rates, wickWindows, rotation, calibrate, _, _, action,
    aperture, _, chosen⟩ :=
    Einstein.exists_aperture_reference c (1/2) 1 half one_pos (fun _ => 1) (fun _ => one_pos)
      1 1 1 1 one_pos one_pos aCap 1 ha one_pos (fun _ _ => 1) E widths cost rate hL ℓ hℓ
      (ε := 1/2) (η := 1/2) (δ := 1/2) half.1 half.1 half 1 1 16 16 test ready
  obtain ⟨shell, place⟩ := tested
  obtain ⟨cal⟩ := calibrate 1
  have hStage : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l := by
    filter_upwards [eventually_ge_atTop ((2 : ℝ)^S.blocks.trialPower)] with l hl
    exact (paid _).trans ((le_max_left _ _).trans (rates l hl).1)
  have wick : ∀ᶠ r in atTop,
      newtonWickCost c S.blocks.a (fun j => bits j) widths (S.design.windows.stage r) ≤ r :=
    (eventually_ge_atTop ((2 : ℝ)^S.blocks.trialPower)).mono fun r hr => (wickWindows r hr).1
  exact ⟨A, ρ, collision, bits, n, j₀, visible, cube, motion, shell, S, Z, Y, cal, onsets,
    strength, mesh, (le_max_left _ _).trans_lt high, layer, tends, margin, action, aperture, chosen, wick,
    slow, rates, index, rotation, place S Y rotation onsets carrier hStage⟩

end QG.Scalar.Dynamics.Radiation
