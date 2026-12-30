import QG.Scalar.Integration.Calibration.RegisteredFractionInstallation
import QG.Scalar.Integration.Operations.RegisteredReferenceSchedule

/-! Select both physical probe prices together with the radial charts.
The last floor can be raised after all eventual stage obligations are paid. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson Canonical.BH.FractionSymbol
open Canonical.BH (FittedPath native)
open Canonical.ClockMargins (referencePath)
open QG.Scalar.Fields QG.Scalar.Geometry
open NativeAntiWickCoherent NativeAperture NativeMeshInputSymbol NativeCoefficientPlacedCover
open private referenceActivationCost_mono from QG.Scalar.Geometry.Radial.Mesh.RadialActivationCost

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 4096

/-- The stage selection precedes the fitted energy, the physical factor
maps and the final polygon floor. Every prescribed schedule test is
retained on the actual starts. The compact symbol covers both branches
of the launch, with the actual translated coefficient tube. -/
theorem exists_registeredFractionSelection {J : ℝ} (a : Canonical.BH.Pair J)
    (base : Schedule) (A : ScheduleInputs) :
    ∃ (C : StageSchedule A) (p : ℕ → ℕ) (hStart : ∀ n, C.start n = r (p n))
      (hGap : ∀ n, p n + 12 ≤ p (n + 1)),
      let s := C.installedDyadicClockSchedule base (C.dyadicDepth_spacing p hStart hGap).1
      ∀ᶠ N in atTop, Nonempty (RegisteredFractionInstallation a
        (Schedule.withPolygonFloor (withThroatThreshold a s) N)) := by
  classical
  obtain ⟨ε, A₀, hε, hA₀, hGerms⟩ := regularFraction_scheduled_launch_germs_of_stage_prices a
  obtain ⟨η, _, hη, hInstall⟩ :=
    regularHeatScheduledTube_paid_install a ε (fun n i => (hε n i).1)
  let U := registeredNativeStage a base 0
  let width n := max (((η n false)⁻¹)^2) (((η n true)⁻¹)^2)
  let extra (m : ℕ) (b : RegularHeatScheduledTubeDepthProbeBudget a U m) :=
    max (max (A₀ m) (width m)) (max (regularFraction_depthBankCost a b.template m)
      (max (registeredLaunchProbeCost b.template) (registeredFractionProbeCost b.template)))
  obtain ⟨F, W, hW, B, hB, T, p, hStart, hGap, hBudget, hRef, hRows⟩ :=
    regularHeatScheduledTube_exists_paid_depth_probe_rows a base A U extra
      (fun m _ => (hA₀ m).trans ((le_max_left _ _).trans (le_max_left _ _)))
  let C : StageSchedule A := T.beforeFixedCost.beforeFixedCost
  refine ⟨C, p, hStart, hGap, ?_⟩
  intro s
  let G j := F (s.m j)
  let seed j := (G j).installBank (registeredNativeStage a s j)
  have hSeed j : (G j).stageMatches (seed j) := ⟨rfl, HEq.rfl, rfl, rfl⟩
  have hCosts : ∀ᶠ j in atTop, ReferenceActivationCost a s 10 j
      (min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j)) ∧
      (G j).fixedCost ≤ r j ^ ScheduleInputs.exponent (s.m j) ∧
      extra (s.m j) (G j) ≤ min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j) :=
    hRef.mono fun j h => ⟨h.1, (hBudget _).1.trans (h.2.trans (min_le_left _ _)),
      (hBudget _).2.trans h.2⟩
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
  obtain ⟨R₀, _, hStages⟩ :=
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
  have hAdmit : ∀ᶠ j in atTop, (V j).valid ∧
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
    exact ⟨hTube, hFloor, hSupport, hOverlap.trans_le (hη _ _).2.1⟩
  have hDepth : ∀ᶠ j in atTop, 2 ≤ s.m j := by
    filter_upwards [(s.slow (fun j => (s.m j : ℝ)) (by simp)).1.eventually_ge_atTop 2]
      with j hj
    exact_mod_cast hj
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hDepth
  filter_upwards [eventually_ge_atTop first, eventually_ge_atTop j₀] with N hNF hN₀
  let σ := Schedule.withPolygonFloor (withThroatThreshold a s) N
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
  refine ⟨⟨S, hValid, fun j hj => hj₀ j (hN₀.trans (hFloor.trans hj)), hModes, hProject,
    fun j => (hData j).2.2.2, hRefFinal, ⟨base, F, hBank, hProbes.mono fun _ h => h.1⟩,
    hPair, hQuartic, ?_⟩⟩
  intro P hMatch hNorm
  have hProj : ∀ᶠ j in atTop, ∀ z : Amp, Amplitude z →
      scalar ((S j).project z) = scalar (nativeRadialPhysicalProject σ j z) :=
    .of_forall fun j _ _ => by rw [hProject j]
  obtain ⟨hEdge, hProbeCost, hProbeNorm, hTail, D, hD, hDS, hCut, hMult⟩ :=
    regularFraction_paid_depthBank_prices a P F S hBank hBankPaid hRefBand hProj hMatch
  have hAPaid := hCosts.mono fun _ h =>
    (max_le_iff.mp (max_le_iff.mp h.2.2).1).1.trans (min_le_left _ _)
  obtain ⟨Y, price, hSmooth, hSupport, hDeriv, hPrice, _, hGerm⟩ :=
    hGerms P S hEdge hProbeCost hProbeNorm hTail D hD hDS hCut hMult
      (.of_forall hModes) hRefFinal hAPaid hProj hMatch hNorm H l (R₁ := R₀)
      (.of_forall fun j => ⟨(G j).HPositive.le, (G j).lPositive⟩) hH hl hAdmit
  let Z : RegisteredFractionExtension P S :=
    ⟨Y, price, hSmooth, hSupport, hDeriv, hPrice, hGerm⟩
  have hRank : subpower atTop r (fun j => ((S j).modes.d : ℝ)) 0 := by
    simp_rw [hModes]
    exact regularHeatScheduledTube_rank_subpower σ
  exact ⟨⟨Z⟩, Z.onTube hTube hRefFinal hProj hMatch hNorm hEdge hProbeCost hTail hRank⟩

end QG.Scalar.Integration
