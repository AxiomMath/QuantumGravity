import QG.Scalar.Dynamics.Einstein.ApertureMesh
import QG.Scalar.Dynamics.Einstein.Transport.OrbitDelayLower
import QG.Scalar.Integration.Experiments.RegisteredPaidProfiles
import QG.Scalar.Scattering.LateTime.Groups.LateOrdinaryRows

/-! `sp:II:generators` and `sp:II:dy:fit`. Select one physical reference with the angular
price of the actual saturation polynomials. Keep the lower clock for every later
continuation, and pay costs depending on the resulting profile. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Witness Fields QG.Scalar.Integration QG.Scalar.Laboratory Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredContinuation RegisteredNearby RegisteredSplitting RegisteredSplitting.ColourSeries

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

attribute [local irreducible] FullCollisionCoreBounds.fullSignedRealization

/-- The aperture is chosen after the two Gram polynomials and before
the switches. The two roundings, the two Newton tests, the paid
calibration and the angular estimates use that same choice. -/
theorem exists_aperture_reference (c : Constants)
    (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1) (hcap : 0 < cap)
    (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C : ℝ) (hμ : 0 < μ) (hg : 0 < g)
    (aCap massFloor : ℝ) (ha : 0 < aCap) (hm : 0 < massFloor)
    (tariff : ℕ → ℕ → ℝ) (E : ScheduleInputs) (widths cost : ℕ → ℝ)
    (rate : ℝ → (ℕ → ℕ) → Canonical.CellRegion.Profiles → ℕ → ℝ)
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
      (_Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a),
      test cube visible j₀ ∧ Tendsto b atTop atTop ∧ (∀ᶠ j in atTop, b j ≤ j) ∧
      Monotone b ∧ (∀ j ≥ 1, b (j+1) ≤ b j + 1) ∧
      (∀ᶠ j in atTop, ∀ i ≤ b j, |tariff (b j) i| ^ (b j * b j) ≤ Real.log (j : ℝ)) ∧
      S.blocks.a ≤ aCap ∧ S.blocks.a ≤ 1 ∧
      newtonOpeningBudget c * Real.sqrt S.blocks.a ≤ min 1 (c.mass^3/230400) ∧
      S.mesh.B < massFloor ∧ max S.mesh.B highFloor < S.design.windows.high ∧
      S.mesh.ε = ε ∧ S.design.windows.δ = δ ∧ S.design.windows.fastStart = fast ∧
      floor < S.blocks.Eres ∧ 16 ≤ S.blocks.Eres ∧ 16 / S.blocks.a ≤ S.blocks.Eres ∧
      (2:ℝ)^(layer+1) ≤ S.design.windows.high ∧
      (∀ e ≥ S.fit.region.carrierStart, c.mass * r visible / 2 < c.mass * e ∧
        (Real.log e)^3 / e ≤ 1) ∧
      TrialOnsets S.design.windows ∧ S.design.windows.stage (2^S.blocks.trialPower) < j₀ ∧
      WindowTests E (einsteinEnergyStageCost c price cost)
        S.design.windows S.blocks.trialPower ∧
      WindowTests E (newtonWindowCost cost (rate S.blocks.a b S.fit.region.profiles))
        S.design.windows S.blocks.trialPower ∧
      WindowTests E (newtonWickCost c S.blocks.a (fun j => b j) widths)
        S.design.windows S.blocks.trialPower ∧
      NewtonLocalRotation Z motion ∧
      (∀ σ, Nonempty (Calibration c S.design.windows S.fit.region.carrierStart σ
        S.blocks.trialPower (einsteinTable c ℓ hℓ))) ∧
      (∃ α ∈ Ioo (1/3 : ℝ) (2/3), PhysicalFittedMatch S.fit α) ∧
      FittedCountBound S.fit ∧ FittedFieldAction S.fit ∧
      ApertureTrial S.fit b widths C ∧ OrbitDelayLower S S.low ∧
      S.fit.region.profiles = selectedAperture c S.blocks.a (fun j => b j) widths C := by
  obtain ⟨price, _, paid⟩ := RegisteredPaidEntry.exists_stagePrice c ℓ hℓ
  obtain ⟨ordinaryCap, _, hOrdinaryCap, belowBudget, ordinary⟩ := late_ordinary_ceilings budget hb
  obtain ⟨A, _, _, _, _, _, hAdjust, _, hSizes, hCap, ρ, hρ, collision, _, hData⟩ :=
    exists_smoothRadialCollision c T₀ (min cap (1/2)) hT₀ (lt_min hcap (by norm_num))
      ordinaryCap hOrdinaryCap μ contact g hμ hg
  have hOrdinary {x : Realized c} (p : Packets x) :
      LateOrdinaryRows p (adjusted A collision.adjustment) :=
    ordinary _ (fun j => (hSizes j).le) p
  obtain ⟨core, reserves, _, _, ceil, sep, deflect⟩ := hData (packets (base c))
  obtain ⟨E₀, hE₀, lowerAt⟩ :=
    core.exists_physicalRadialBounds reserves.ordinary reserves.frozen reserves.rows
      (ϑ := trialPhysicalLogCutoff c) rfl
  obtain ⟨a₀, ha₀, chooseFamily⟩ := exists_aperture_family (base c) C
  have hm₀ := planck_pos c
  have hop := newtonOpeningBudget_pos c
  let radius := min 1 (c.mass^3/230400) / newtonOpeningBudget c
  have hRadius : 0 < radius := by unfold radius; positivity
  let a := min (min a₀ aCap) (min 1 (radius^2))
  have ha' : 0 < a := lt_min (lt_min ha₀ ha) (lt_min one_pos (sq_pos_of_pos hRadius))
  have ha₁ : a ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hMargin : newtonOpeningBudget c * Real.sqrt a ≤ min 1 (c.mass^3/230400) := by
    apply (le_div_iff₀' hop).mp
    exact (Real.sqrt_le_sqrt (show a ≤ radius^2 from
      (min_le_right _ _).trans (min_le_right _ _))).trans_eq (Real.sqrt_sq hRadius.le)
  let B := min (massFloor/2) (E₀/c.mass)
  have hB : 0 < B := lt_min (half_pos hm) (div_pos hE₀ hm₀)
  obtain ⟨b, mono, tends, step, slow⟩ := exists_slowReserveIndex tariff
  have index := slow.mono fun _ h => h.1
  have h4 : a ≤ 4 := ha₁.trans (by norm_num)
  have family : ApertureFamily core.fullSignedRealization a (fun j => b j) widths C
      (selectedAperture c a (fun j => b j) widths C) := by
    unfold FullCollisionCoreBounds.fullSignedRealization
    exact aperture_family_before core.fullSignedComparisonData
      (chooseFamily ⟨ha', (min_le_left _ _).trans (min_le_left _ _)⟩ h4 b tends index widths hL)
  obtain ⟨n, cube, j, _, choice⟩ := exists_choice c 25 hη
  obtain ⟨visible, rows, dates⟩ := ((newton_rows c cube).and (ready cube)).exists
  obtain ⟨start, hstart, carrier⟩ := occupied_start c (B := c.mass * r visible)
    (mul_pos hm₀ (by unfold r; positivity))
  let high := max (max B highFloor + 1) ((2:ℝ)^(layer+1))
  have hh : max B highFloor < high :=
    (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_left _ _)
  have hBh : B < high := (le_max_left _ _).trans_lt hh
  obtain ⟨W, M, blocks, hRes, fit, chosen, hMB, hMε, hHigh, hδ', hFast, hCa, hFloor, h16,
      hSoft, _, onsets, logBound, windows, wick, calibrate, hCarrier, ⟨α,hα,physical⟩,
      count, action, aperture⟩ :=
    exists_aperture_mesh_on core.fullSignedRealization (b := b) family h4 E
      (fun F => einsteinEnergyStageCost c price (newtonWindowCost cost (rate a b F)))
      ℓ hℓ hB hε (hB.trans hBh) hδ hstart fast floor
  have hME : c.mass * M.B ≤ E₀ := by
    rw [hMB,mul_comm]
    exact (le_div_iff₀ hm₀).mp (min_le_right _ _)
  have hMH : M.B < W.high := by rw [hMB,hHigh]; exact hBh
  obtain ⟨low, lower⟩ := lowerAt M hME
  let S : RadialRegistration.Selection c (adjusted A collision.adjustment) :=
    ⟨core, ceil, reserves.gain, sep, deflect, M, Canonical.RadialDelay.physicalDelayDesign c M W,
      blocks, hRes, low, fit, by
        intro U hU
        apply lower U hMH
        · rw [hU]
          exact physical.toFittedClassMatch
        · rw [hU]
          exact count⟩
  obtain ⟨energyTests, rateTests⟩ := Marked.profile_windows
    (price := price) (cost := cost) (rate := rate a b fit.region.profiles) windows
  obtain ⟨j₀, ⟨hj, late⟩, row, tested⟩ := (((eventually_ge_atTop j).and
    (eventually_gt_atTop (W.stage (2^blocks.trialPower)))).and (rows.and dates)).exists
  obtain ⟨Z⟩ := choice j₀ hj W (stageBound_of_trial logBound late)
  obtain ⟨⟨motion, rotation⟩, select⟩ := row onsets Z
  obtain ⟨Y⟩ := select fit.region.carrierStart hδ.1 blocks.a_pos
  refine ⟨price, paid, A, ρ, collision, hAdjust,
    (le_max_right _ _).trans (hCap.le.trans (min_le_right _ _)),
    fun j => (hSizes j).trans_le (belowBudget j), hCap.trans_le (min_le_left _ _), hρ,
    reserves.frozen, hOrdinary, b, n, j₀, visible, cube, motion, S, Z, Y, tested, tends,
    index, mono, step, slow.mono fun _ h => h.2,
    hCa.trans_le ((min_le_left _ _).trans (min_le_right _ _)), hCa.trans_le ha₁,
    ?_, ?_, ?_, hMε, hδ', hFast, hFloor, h16, ?_,
    (le_max_right _ _).trans hHigh.ge, ?_, onsets, late, energyTests, ?_, ?_,
    rotation, ?_, ⟨α,hα,physical⟩, count, action, aperture, ?_, ?_⟩
  · change newtonOpeningBudget c * Real.sqrt blocks.a ≤ _
    rw [hCa]
    exact hMargin
  · exact hMB.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hm))
  · change max M.B highFloor < W.high
    rw [hMB,hHigh]
    exact hh
  · change 16 / blocks.a ≤ _
    rw [hCa]
    exact hSoft
  · intro e he
    exact carrier e (hCarrier.ge.trans he)
  · rw [← hCa] at rateTests
    exact rateTests
  · rw [← hCa] at wick
    exact wick
  · rw [← hCarrier] at calibrate
    exact calibrate
  · intro d U hHigh' hFit hCount
    exact lower U hHigh' hFit hCount
  · change fit.region.profiles = selectedAperture c blocks.a _ _ _
    rw [hCa]
    exact chosen

end QG.Scalar.Dynamics.Einstein
