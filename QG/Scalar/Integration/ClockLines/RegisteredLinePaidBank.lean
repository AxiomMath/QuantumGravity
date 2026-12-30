import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateRegisteredBank
import QG.Scalar.Integration.ClockLines.RegisteredLineFractionSymbol

/-! The compact occupation cover and the launch extension use one radial solve. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff NNReal

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Canonical.BH.FractionSymbol
open Canonical.ClockMargins (referencePath)
open Fields QG.Scalar.Geometry
open NativeAntiWickCoherent NativeAperture NativeMeshInputSymbol NativeCoefficientPlacedCover
open private referenceActivationCost_mono from QG.Scalar.Geometry.Radial.Mesh.RadialActivationCost
open private paid_depth_probe_rows_of_bank from QG.Scalar.Fields.Energy.Traces.RegularEnergyGateRegisteredBank

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3500000

/-- The admitted charts work for all occupation radii. The symbol
can depend on these radii and precedes either launch. -/
def LineFractionBank {J : ℝ} (a : Canonical.BH.Pair J) {s : Schedule}
    (S : ∀ j, Stage s j) : Prop :=
  ∃ R₀ > (0 : ℝ), ∀ Q : ℕ → ℝ,
    ∃ (B : ∀ j, MeshSpace (S j).modes → ℝ) (D : ℕ → ℕ → ℝ≥0),
      (∀ j, ContDiff ℝ (s.m j) (B j)) ∧ (∀ j, HasCompactSupport (B j)) ∧
      (∀ j, ∀ k ≤ s.m j, ∀ w, ‖iteratedFDeriv ℝ k (B j) w‖ ≤ D j k) ∧
      (∀ k, subpower atTop r (fun j => (D j k : ℝ)) 0) ∧
      ∀ᶠ j in atTop, ∀ w ∈ lineFractionCover a (S j) R₀ (Q j),
        B j w = (S j).localSymbol (amplitude (S j) (projectCoefficients (S j) w))

/-- Use the smaller overlap width and pay the larger price in the
depth-bank construction. Keep the chart conclusions at the installed
stage through every sufficiently late polygon floor. -/
theorem exists_lineCoveredBank {J : ℝ}
    (a : Canonical.BH.Pair J) (A : ScheduleInputs) (extra : StageSchedule A → ScheduleInputs)
    (early : StageSchedule A) (q : ℕ → ℕ)
    (hStart : ∀ n, early.start n = r (q n)) (hGap : ∀ n, q n + 12 ≤ q (n + 1)) :
    let base := registeredBaseClock 0 registeredClockGrowth early.regularBand
      registeredClockGrowth_slow early.regularBand_slow early.regularBand_aperture
    ∀ (G : ∀ m, RegularHeatScheduledTubeDepthProbeBudget a (registeredNativeStage a base 0) m)
      (W : ℕ → ℝ), (∀ m, 0 ≤ W m) →
      ∃ D : RegisteredClockStarts a A extra, D.early = early ∧ D.q = q ∧
        ∀ᶠ N in atTop, QG.Scalar.Microscopic.PhysicalLiveCarrier.exists_floor.choose ≤ N ∧
          let s := D.schedule N
          ∃ V : RegisteredFractionInstallation a s,
            LineFractionBank a V.stage ∧ (∀ j, (G (s.m j)).stageMatches (V.stage j)) ∧
            ∀ j ≥ s.floor, max (W (s.m j)) (G (s.m j)).fixedCost ≤
              min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j) := by
  classical
  intro base F W hW
  obtain ⟨ε₀, A₀, hε₀, _, hGerms⟩ := regularFraction_scheduled_launch_germs_of_stage_prices a
  obtain ⟨ε₁, A₁, hε₁, _, hCover⟩ := lineFractionCover_symbol a
  obtain ⟨η, _, hη, hInstall⟩ := regularHeatScheduledTube_paid_install a
    (fun n i => min (ε₀ n i) (ε₁ n i)) (fun n i => lt_min (hε₀ n i).1 (hε₁ n i).1)
  let U := registeredNativeStage a base 0
  let width n := max (((η n false)⁻¹)^2) (((η n true)⁻¹)^2)
  let cost m := max (max (max (A₀ m) (A₁ m)) (width m))
    (max (regularFraction_depthBankCost a (F m).template m)
      (max (registeredLaunchProbeCost (F m).template) (registeredFractionProbeCost (F m).template)))
  let total m := max (cost m) (W m)
  let requests := (registeredReferenceInputs a early).addStages (extra early)
  obtain ⟨Q, hQ, B, hB, T, p, hp, hpg, hBudget, hRef, hRows⟩ :=
    paid_depth_probe_rows_of_bank a base requests U F total (fun m => (hW m).trans (le_max_right _ _))
  let D : RegisteredClockStarts a A extra :=
    ⟨early, q, hStart, hGap, T.beforeFixedCost.beforeFixedCost, p, hp, hpg⟩
  refine ⟨D, rfl, rfl, ?_⟩
  let s := D.raw
  let G j := F (s.m j)
  let seed j := (G j).installBank (registeredNativeStage a s j)
  have hSeed j : (G j).stageMatches (seed j) := ⟨rfl, HEq.rfl, rfl, rfl⟩
  have hCosts : ∀ᶠ j in atTop, ReferenceActivationCost a s 10 j
      (min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j)) ∧
      (G j).fixedCost ≤ r j ^ ScheduleInputs.exponent (s.m j) ∧
      cost (s.m j) ≤ min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j) :=
    hRef.mono fun j h => ⟨h.1, (hBudget _).1.trans (h.2.trans (min_le_left _ _)),
      (le_max_left _ _).trans ((hBudget _).2.trans h.2)⟩
  have hWidth : ∀ᶠ j in atTop, ∀ i, ((η (s.m j) i)⁻¹)^2 ≤ 2 * s.band j := by
    filter_upwards [hCosts] with j h i
    have hPay := (max_le_iff.mp (max_le_iff.mp h.2.2).1).2.trans (min_le_right _ _)
    cases i
    · exact (le_max_left _ _).trans hPay
    · exact (le_max_right _ _).trans hPay
  have hRefBand := hCosts.mono fun _ h => referenceActivationCost_mono h.1 (min_le_right _ _)
  let d j := (G j).d
  let H j := (G j).H
  let l j := (G j).l
  let K j := (G j).K
  let ρ j := 1 / s.band j ^ (8 : ℕ)
  have hH : subpower atTop r H 0 :=
    regularHeatScheduledTube_subpower_of_paid_depth s H (hCosts.mono fun j h =>
      ⟨(G j).HPositive.le, (G j).fixedCost_bounds.2.2.2.1.trans h.2.1⟩)
  have hl : subpower atTop r (fun j => (l j)⁻¹) 0 :=
    regularHeatScheduledTube_subpower_of_paid_depth s _ (hCosts.mono fun j h =>
      ⟨(inv_pos.mpr (G j).lPositive).le, (G j).fixedCost_bounds.2.2.2.2.1.trans h.2.1⟩)
  have hRows := hRows seed (.of_forall hSeed)
  have hSlab := hRows.mono fun _ h R hr i t ht => (h.2.2 R hr i t ht).1
  have hProbe := hRows.mono fun _ h R hr i t ht => (h.2.2 R hr i t ht).2.2.2
  have hMargin : ∀ᶠ j in atTop, 2 ≤ s.band j ∧ 0 ≤ s.band j ∧
      0 < d j ∧ 0 < H j ∧ 0 < l j ∧ 0 < ρ j ∧ ρ j ≤ 1 / s.band j ^ (8 : ℕ) ∧
      (d j)⁻¹ ≤ 2 * s.band j ∧ K j ≤ 2 * s.band j := by
    filter_upwards [hRows, (s.slow s.band (by simp)).1.eventually_ge_atTop 2] with j h hj
    have hb := (s.slow s.band (by simp)).2.2 j
    exact ⟨hj, hb.le, (G j).dPositive, (G j).HPositive, (G j).lPositive,
      div_pos one_pos (pow_pos hb _), le_rfl, h.1, h.2.1⟩
  obtain ⟨R₀, hR₀, hStages⟩ :=
    hInstall seed s.band ρ d H l K hRefBand hWidth hSlab hMargin hProbe
  obtain ⟨first, hFirst⟩ := eventually_atTop.mp hStages
  let V j := if h : first ≤ j then (hFirst j h).choose else seed j
  have hLate j (hj : first ≤ j) : V j = (hFirst j hj).choose := dite_eq_left hj
  have hData j : (G j).stageMatches (V j) ∧
      (V j).modes = (nativeRadialMeshSpeciesCoordinates s j).modes ∧
      (V j).project = nativeRadialPhysicalProject s j ∧
      (V j).taper = (registeredNativeStage a s j).taper := by
    by_cases hj : first ≤ j
    · rw [hLate j hj]
      obtain ⟨_, _, hm, hp, hc, hb, he, hCut, ht, _⟩ := (hFirst j hj).choose_spec
      exact ⟨⟨hc, hb, he, hCut⟩, hm, hp, ht⟩
    · rw [show V j = seed j from dite_eq_right hj]
      exact ⟨hSeed j, rfl, rfl, rfl⟩
  have hAdmit (ε : ℕ → Bool → ℝ) (hε : ∀ n i, min (ε₀ n i) (ε₁ n i) ≤ ε n i) :
      ∀ᶠ j in atTop, (V j).valid ∧
      ∀ γ : regularHeatScheduledTubeActivationIndex s R₀ j,
        (a.ref γ.val.2.1).evolution.launch 8 + γ.val.2.2 ∈
          regularHeatScheduledTubeSlab a (s.m j) γ.val.2.1 ∧
        ∀ q ∈ placedCoefficients (V j) (regularHeatScheduledTubeReference a γ) (s.band j) (ρ j),
          amplitude (V j) q ∈ (V j).tube ∧ l j ≤ aperture (V j) q ∧
          Function.support (weight (V j).probe (V j).cutoff (amplitude (V j) q)) ⊆
            closedBall (0 : Space3) (H j + s.band j) ∧
          xNorm 6 (dilatedEnergy (γ.val.1 / r j)⁻¹
            (toEnergy units (NativeRadialRatio.datum (V j) q)) -
              referencePath a γ.val.2.1 γ.val.2.2) < ε (s.m j) γ.val.2.1 := by
    filter_upwards [eventually_ge_atTop first, hSlab] with j hj hs
    rw [hLate j hj]
    obtain ⟨hValid, _, _, _, _, _, _, _, _, _, hChart, _⟩ := (hFirst j hj).choose_spec
    refine ⟨hValid, fun γ => ⟨hs _ γ.property.2.1 _ _ γ.property.2.2, ?_⟩⟩
    intro q hq
    obtain ⟨hTube, hFloor, _, hSupport, hOverlap⟩ := hChart γ q hq
    exact ⟨hTube, hFloor, hSupport, hOverlap.trans_le ((hη _ _).2.1.trans (hε _ _))⟩
  have hDepth : ∀ᶠ j in atTop, 2 ≤ s.m j := by
    filter_upwards [(s.slow (fun j => (s.m j : ℝ)) (by simp)).1.eventually_ge_atTop 2]
      with j hj
    exact_mod_cast hj
  have hLive : ∀ᶠ j in atTop, 2 ≤ s.m j ∧
      max (W (s.m j)) (G j).fixedCost ≤ min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j) :=
    (hDepth.and hRef).mono fun _ h => ⟨h.1, max_le
      ((le_max_right _ _).trans ((hBudget _).2.trans h.2.2)) ((hBudget _).1.trans h.2.2)⟩
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hLive
  filter_upwards [eventually_ge_atTop first, eventually_ge_atTop j₀,
    eventually_ge_atTop QG.Scalar.Microscopic.PhysicalLiveCarrier.exists_floor.choose] with N hNF hN₀ hCarrier
  let σ := D.schedule N
  let S j := registeredFloorStage a N (V j)
  have hFloor : N ≤ σ.floor := le_max_left _ _
  have hBank j : (F (σ.m j)).stageMatches (S j) := (hData j).1
  have hModes j : (S j).modes = (nativeRadialMeshSpeciesCoordinates σ j).modes :=
    registeredFloorStage_modes a N _ (hData j).2.1
  have hProject j : (S j).project = nativeRadialPhysicalProject σ j :=
    registeredFloorStage_project a N _ (hData j).2.2.1
  have hValid (j) (hj : σ.floor ≤ j) : (S j).valid := by
    have hf := hNF.trans (hFloor.trans hj)
    apply (registeredFloorStage_valid a N (V j)).mpr
    rw [hLate j hf]
    exact (hFirst j hf).choose_spec.1
  have hTube : ∀ᶠ j in atTop, (S j).tube = regularHeatScheduledTubePlacedAmplitudes a σ j R₀
      (σ.band j) (1 / σ.band j ^ (8 : ℕ)) := by
    filter_upwards [eventually_ge_atTop first] with j hj
    change (V j).tube = _
    rw [hLate j hj]
    exact (hFirst j hj).choose_spec.2.1
  have hBankPaid := hCosts.mono fun _ h => (max_le_iff.mp (max_le_iff.mp h.2.2).2).1
  have hProbes := hCosts.mono fun _ h =>
    max_le_iff.mp ((max_le_iff.mp (max_le_iff.mp h.2.2).2).2.trans (min_le_left _ _))
  obtain ⟨hPair, hQuartic⟩ := registeredFractionProbePrices F S hBank
    (hProbes.mono fun _ h => h.2)
  have hRefFinal : ∀ᶠ j in atTop, ReferenceActivationCost a σ 10 j
      (min (r j ^ ScheduleInputs.exponent (σ.m j)) (2 * σ.band j)) :=
    hCosts.mono fun _ h => h.1
  have hAPaid := hCosts.mono fun _ h =>
    max_le_iff.mp ((max_le_iff.mp (max_le_iff.mp h.2.2).1).1.trans (min_le_left _ _))
  have cover : LineFractionBank a S :=
    ⟨R₀, hR₀, fun radius =>
      hCover F S R₀ hR₀ radius hBank hBankPaid (.of_forall hModes) hRefFinal
        (hAPaid.mono fun _ h => h.2) H l
        (.of_forall fun j => ⟨(G j).HPositive.le, (G j).lPositive⟩) hH hl
        (hAdmit ε₁ (fun _ _ => min_le_right _ _))⟩
  refine ⟨hCarrier, ⟨S, hValid, fun j hj => (hj₀ j (hN₀.trans (hFloor.trans hj))).1, hModes,
    hProject, fun j => (hData j).2.2.2, hRefFinal, ⟨base, F, hBank, hProbes.mono fun _ h => h.1⟩,
    hPair, hQuartic, ?_⟩, cover, hBank, fun j hj => (hj₀ j (hN₀.trans (hFloor.trans hj))).2⟩
  intro P hMatch hNorm
  have hProj : ∀ᶠ j in atTop, ∀ z : Amp, Amplitude z →
      scalar ((S j).project z) = scalar (nativeRadialPhysicalProject σ j z) :=
    .of_forall fun j _ _ => by rw [hProject j]
  obtain ⟨hEdge, hProbeCost, hProbeNorm, hTail, D, hD, hDS, hCut, hMult⟩ :=
    regularFraction_paid_depthBank_prices a P F S hBank hBankPaid hRefBand hProj hMatch
  obtain ⟨Y, price, hSmooth, hSupport, hDeriv, hPrice, _, hGerm⟩ :=
    hGerms P S hEdge hProbeCost hProbeNorm hTail D hD hDS hCut hMult
      (.of_forall hModes) hRefFinal (hAPaid.mono fun _ h => h.1) hProj hMatch hNorm H l (R₁ := R₀)
      (.of_forall fun j => ⟨(G j).HPositive.le, (G j).lPositive⟩) hH hl
      (hAdmit ε₀ (fun _ _ => min_le_left _ _))
  let Z : RegisteredFractionExtension P S :=
    ⟨Y, price, hSmooth, hSupport, hDeriv, hPrice, hGerm⟩
  have hRank : subpower atTop r (fun j => ((S j).modes.d : ℝ)) 0 := by
    simp_rw [hModes]
    exact regularHeatScheduledTube_rank_subpower σ
  exact ⟨⟨Z⟩, Z.onTube hTube hRefFinal hProj hMatch hNorm hEdge hProbeCost hTail hRank⟩

/-- Retain the supplied probe bank and early starts. Once the floor is late
enough, both prices fit the same cap at every live dyad. -/
theorem exists_linePaidBank {J : ℝ}
    (a : Canonical.BH.Pair J) (A : ScheduleInputs) (extra : StageSchedule A → ScheduleInputs)
    (early : StageSchedule A) (q : ℕ → ℕ)
    (hStart : ∀ n, early.start n = r (q n)) (hGap : ∀ n, q n + 12 ≤ q (n + 1)) :
    let base := registeredBaseClock 0 registeredClockGrowth early.regularBand
      registeredClockGrowth_slow early.regularBand_slow early.regularBand_aperture
    ∀ (G : ∀ m, RegularHeatScheduledTubeDepthProbeBudget a (registeredNativeStage a base 0) m)
      (W : ℕ → ℝ), (∀ m, 0 ≤ W m) →
      ∃ D : RegisteredClockStarts a A extra, D.early = early ∧ D.q = q ∧
        ∀ᶠ N in atTop, QG.Scalar.Microscopic.PhysicalLiveCarrier.exists_floor.choose ≤ N ∧
          let s := D.schedule N
          ∃ V : RegisteredFractionInstallation a s,
            (∀ j, (G (s.m j)).stageMatches (V.stage j)) ∧
            ∀ j ≥ s.floor, max (W (s.m j)) (G (s.m j)).fixedCost ≤
              min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j) := by
  intro base G W hW
  obtain ⟨D, e, p, installed⟩ := exists_lineCoveredBank a A extra early q hStart hGap G W hW
  refine ⟨D, e, p, ?_⟩
  filter_upwards [installed] with N h
  obtain ⟨hN, V, _, stages, paid⟩ := h
  exact ⟨hN, V, stages, paid⟩

end QG.Scalar.Integration.RegisteredClockBlocks
