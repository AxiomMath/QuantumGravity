import QG.Scalar.Dynamics.Einstein.Transport.OrbitDelayLower
import QG.Scalar.Integration.Experiments.RegisteredPaidProfiles
import QG.Scalar.Scattering.LateTime.Groups.LateOrdinaryRows

/-! Select the physical reference and one lower clock for every admissible delay. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Witness Fields QG.Scalar.Integration QG.Scalar.Laboratory Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredContinuation RegisteredNearby RegisteredSplitting RegisteredSplitting.ColourSeries

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

theorem exists_orbit_reference (c : Constants)
    (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1) (hcap : 0 < cap)
    (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C : ℝ) (hμ : 0 < μ) (hg : 0 < g) (hC : 0 < C)
    (aCap massFloor : ℝ) (ha : 0 < aCap) (hm : 0 < massFloor)
    (tariff : ℕ → ℕ → ℝ) (E : ScheduleInputs) (widths cost : ℕ → ℝ)
    (rate : ℝ → (ℕ → ℕ) → ℕ → ℝ)
    (hL : Tendsto widths atTop atTop) (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hδ : δ ∈ Ioo 0 1)
    (fast layer : ℕ) (highFloor floor : ℝ)
    (test : ∀ {n}, WickVertexCubeFamily n → ℕ → ℕ → Prop)
    (ready : ∀ {n} (cube : WickVertexCubeFamily n),
      ∀ᶠ visible in atTop, ∀ᶠ j₀ in atTop, test cube visible j₀) :
    ∃ price : ℕ → ℝ, RegisteredPaidEntry.PaidEntrance c ℓ hℓ price ∧
    ∃ (A : CollisionData) (ρ : ℝ) (collision : SmoothMixedCollision c A ρ),
      A.adjust = 0 ∧ A.Rs ≤ 1/2 ∧ (∀ j, A.R j < budget j) ∧
      max (A.R 5) A.Rs < cap ∧ ρ < T₀ ∧
      UpperFrozenReserve (packets (base c)) (adjusted A collision.adjustment) ∧
      (∀ {x : Realized c} (p : Packets x), LateOrdinaryRows p (adjusted A collision.adjustment)) ∧
    ∃ (b : ℕ → ℕ) (n j₀ visible : ℕ) (cube : WickVertexCubeFamily n)
      (motion : Bool → NewtonLocalGroup c)
      (S : RadialRegistration.Selection c (adjusted A collision.adjustment))
      (Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows)
      (_Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a)
      (_trial : ChosenTrial S.fit completedSectors b widths C)
      (lower : Canonical.LowerClock.Data S.core.fullSignedPackets (adjusted A collision.adjustment)
        (trialPhysicalLogCutoff c) canonicalActiveBands (c.mass * S.mesh.B)),
      test cube visible j₀ ∧ Tendsto b atTop atTop ∧ (∀ᶠ j in atTop, b j ≤ j) ∧
      S.blocks.a ≤ aCap ∧ S.blocks.a ≤ 1 ∧ S.mesh.B < massFloor ∧
      S.mesh.B < S.design.windows.high ∧ S.mesh.ε = ε ∧
      (2:ℝ)^(layer+1) ≤ S.design.windows.high ∧
      (∀ e ≥ S.fit.region.carrierStart, c.mass * r visible / 2 < c.mass * e ∧
        (Real.log e)^3 / e ≤ 1) ∧
      TrialOnsets S.design.windows ∧ S.design.windows.stage (2^S.blocks.trialPower) < j₀ ∧
      WindowTests E (einsteinEnergyStageCost c price cost)
        S.design.windows S.blocks.trialPower ∧
      WindowTests E (newtonWindowCost cost (rate S.blocks.a b))
        S.design.windows S.blocks.trialPower ∧
      WindowTests E (newtonWickCost c S.blocks.a (fun j => b j) widths)
        S.design.windows S.blocks.trialPower ∧
      NewtonLocalRotation Z motion ∧
      (∀ σ, Nonempty (Calibration c S.design.windows S.fit.region.carrierStart σ
        S.blocks.trialPower (einsteinTable c ℓ hℓ))) ∧
      (∃ α ∈ Ioo (1/3 : ℝ) (2/3), PhysicalFittedMatch S.fit α) ∧
      FittedCountBound S.fit ∧ FittedFieldAction S.fit ∧
      OrbitDelayLower S lower := by
  obtain ⟨price, _, paid⟩ := RegisteredPaidEntry.exists_stagePrice c ℓ hℓ
  obtain ⟨ordinaryCap, _, hOrdinaryCap, belowBudget, ordinary⟩ := late_ordinary_ceilings budget hb
  obtain ⟨limits, _, hLimits, belowOrdinary, frozen⟩ := exists_upperFrozenReserve ordinaryCap hOrdinaryCap
  obtain ⟨A, _, _, _, _, _, hAdjust, _, hSizes, hCap, ρ, hρ, collision, _, post⟩ :=
    exists_clocked_newton c T₀ (min cap (1/2)) hT₀ (lt_min hcap (by norm_num))
      limits hLimits μ contact g C hμ hg hC
  have hFrozen := frozen (adjusted A collision.adjustment) (fun j => (hSizes j).le) (packets (base c))
  have hOrdinary {x : Realized c} (p : Packets x) :
      LateOrdinaryRows p (adjusted A collision.adjustment) :=
    ordinary _ (fun j => (hSizes j).le.trans (belowOrdinary j)) p
  obtain ⟨_, _, _, hBand, hRows, core, _, _⟩ := collision.installation (packets (base c))
  obtain ⟨E₀, hE₀, lowerAt⟩ :=
    core.exists_physicalRadialBounds hBand hFrozen hRows (ϑ := trialPhysicalLogCutoff c) rfl
  obtain ⟨trialCap, hTrialCap, chooseTrial⟩ := exists_trial_cap c
  obtain ⟨a, hScale, B, hRadius, later⟩ :=
    post (min aCap trialCap) (min (massFloor/2) (E₀/c.mass))
      (lt_min ha hTrialCap.1) (lt_min (half_pos hm) (div_pos hE₀ (planck_pos c)))
  obtain ⟨b, _, hTends, _, hSlow, windows⟩ := later tariff
  have hSlowIndex := hSlow.mono fun _ h => h.1
  obtain ⟨n, cube, choose⟩ := windows E widths
    (einsteinEnergyStageCost c price (newtonWindowCost cost (rate a b))) hL ℓ hℓ hε hη hδ
  obtain ⟨visible, ⟨start, _, select⟩, readyDates⟩ := (choose.and (ready cube)).exists
  obtain ⟨carrier, stages⟩ := select start le_rfl
  obtain ⟨W, power, hHigh, hLayer, _, _, _, onsets, _, paidTests, wick, _, late⟩ :=
    stages fast layer highFloor floor
  obtain ⟨energyTests, rateTests⟩ := Marked.profile_windows
    (price := price) (cost := cost) (rate := rate a b) paidTests
  obtain ⟨j₀, ⟨hIndex, Z, _, motion, rotation, Y, _, α, hα, profiles⟩, hTest⟩ :=
    (late.and readyDates).exists
  obtain ⟨S, hB, hMeshε, hW, _, _, hA, hPower, _, _, _, _, hStart, fit, counts,
    calibrate, controlled, action, _⟩ :=
    profiles (fun j => (2 : ℝ)^(-(j : ℝ))) (fun j => (2 : ℝ)^(4*j))
      (fun _ => ⟨by positivity, le_rfl⟩) (fun _ => le_rfl)
  have meshFloor : S.mesh.B < massFloor := by
    rw [hB]
    exact (hRadius.2.trans (min_le_left _ _)).trans_lt (half_lt_self hm)
  have meshHigh : S.mesh.B < S.design.windows.high := by
    rw [hB, hW]
    exact (le_max_left _ _).trans_lt hHigh
  have meshEnergy : c.mass * S.mesh.B ≤ E₀ := by
    rw [hB, mul_comm]
    exact (le_div_iff₀ (planck_pos c)).mp (hRadius.2.trans (min_le_right _ _))
  obtain ⟨lower, lowerLaw⟩ := lowerAt S.mesh meshEnergy
  have hLower : OrbitDelayLower S lower := by
    intro d U hHigh' hFit hCount
    exact lowerLaw U hHigh' hFit hCount
  subst W a power start
  have hTrialScale := hScale.2.trans (min_le_right _ _)
  obtain ⟨trial⟩ := chooseTrial S hTrialScale hC hTends hSlowIndex hL wick controlled
  exact ⟨price, paid, A, ρ, collision, hAdjust,
    (le_max_right _ _).trans (hCap.le.trans (min_le_right _ _)),
    fun j => (hSizes j).trans_le ((belowOrdinary j).trans (belowBudget j)),
    hCap.trans_le (min_le_left _ _), hρ, hFrozen, hOrdinary,
    b, n, j₀, visible, cube, motion, S, Z, Y, trial, lower, hTest, hTends, hSlowIndex,
    hScale.2.trans (min_le_left _ _), hTrialScale.trans hTrialCap.2, meshFloor, meshHigh, hMeshε,
    hLayer, carrier, onsets, hIndex, energyTests, rateTests, wick, rotation, calibrate,
    ⟨α, hα, fit⟩, counts, action, hLower⟩

end QG.Scalar.Dynamics.Einstein
