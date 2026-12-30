import QG.Scalar.Integration.Operations.RegisteredCommonClock

/-! Register a previously selected depthwise fraction bank on the common clock. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Canonical.BH.FractionSymbol
open Canonical.BH (FittedPath native)
open Canonical.ClockMargins (referencePath)
open QG.Scalar.Integration QG.Scalar.Geometry
open NativeAntiWickCoherent NativeAperture NativeMeshInputSymbol NativeCoefficientPlacedCover
open private referenceActivationCost_mono from QG.Scalar.Geometry.Radial.Mesh.RadialActivationCost
open private depth_four_le from QG.Scalar.Integration.Operations.ScheduledReferenceActivation
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 4096

/-- Pay the specified bank's support and aperture constants on the activation slabs. -/
private theorem paid_depth_probe_rows_of_bank {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (base : Schedule) (A : ScheduleInputs) (T : Stage base 0)
    (F : ∀ m, RegularHeatScheduledTubeDepthProbeBudget a T m)
    (extra : ℕ → ℝ) (hExtra : ∀ m, 0 ≤ extra m) :
    ∃ (W : ℕ → ℝ) (hW : ∀ n, 0 ≤ W n)
      (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n)
      (C : StageSchedule ((A.withFixedCost W hW).withFixedCost B hB)) (p : ℕ → ℕ)
      (hStart : ∀ n, C.start n = r (p n)) (hGap : ∀ n, p n + 12 ≤ p (n + 1)),
      (∀ m, (F m).fixedCost ≤ W m ∧ extra m ≤ W m) ∧
      let s := C.installedDyadicClockSchedule base (C.dyadicDepth_spacing p hStart hGap).1
      (∀ᶠ j in atTop,
        ReferenceActivationCost a s 10 j (min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j)) ∧
        W (s.m j) ≤ min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j)) ∧
      ∀ (S : ∀ j, Stage s j),
        (∀ᶠ j in atTop, (F (s.m j)).stageMatches (S j)) →
        ∀ᶠ j in atTop,
          let P := F (s.m j)
          P.d⁻¹ ≤ 2 * s.band j ∧ P.K ≤ 2 * s.band j ∧
          ∀ R, active R j → ∀ i : Bool, ∀ t ∈ Icc 0 (2 * activation s R / R),
            let v := native R j (referencePath a i t)
            (a.ref i).evolution.launch 8 + t ∈ regularHeatScheduledTubeSlab a (s.m j) i ∧
            4 * (S j).edge ≤ probePower (S j).probe v ∧
            4 * (S j).edge ≤ probePower (S j).probe (weightedAmp v (fun k => (S j).taper ‖k‖)) ∧
            ∀ u : Amp, Amplitude u →
              lpNorm (fun k => u k sc - v k sc) 2 volume < P.d →
                regularHeatScheduledTubeProbeRow (S j).probe (S j).cutoff u v P.H P.l P.K := by
  let W (m : ℕ) := max (F m).fixedCost (extra m)
  have hW (m : ℕ) : 0 ≤ W m := (hExtra m).trans (le_max_right _ _)
  obtain ⟨B, hB, C, p, hStart, hGap, hPaid⟩ :=
    exists_paidRegularActivationSchedule a base A W hW
  let steps := C.dyadicDepth_spacing p hStart hGap
  let s := C.installedDyadicClockSchedule base steps.1
  refine ⟨W, hW, B, hB, C, p, hStart, hGap, fun _ => ⟨le_max_left _ _, le_max_right _ _⟩,
    hPaid, ?_⟩
  intro S hMatch
  filter_upwards [hPaid, hMatch] with j hPaid hMatch
  let P := F (s.m j)
  change P.d⁻¹ ≤ 2 * s.band j ∧ P.K ≤ 2 * s.band j ∧ _
  have hCap : P.fixedCost ≤ 2 * s.band j :=
    (le_max_left _ _).trans (hPaid.2.trans (min_le_right _ _))
  obtain ⟨_, hOuter, hd, _, _, hK, _⟩ := P.fixedCost_bounds
  refine ⟨hd.trans hCap, hK.trans hCap, ?_⟩
  intro R hR i t ht v
  have hHeight : s.h (j + 4) ≤ max 100 (s.m j + 1 : ℝ) := by
    apply max_le_max le_rfl
    exact_mod_cast (depth_four_le steps.1 steps.2 j)
  let τ := (a.ref i).evolution.launch 8 + t
  have hτ : τ ∈ regularHeatScheduledTubeSlab a (s.m j) i :=
    ⟨le_add_of_nonneg_right ht.1, add_le_add_right
      (ht.2.trans ((activation_relative_le_fourth s hR).trans
        (mul_le_mul_of_nonneg_left hHeight (by norm_num)))) _⟩
  have hL := active_ratio R j hR
  have hPower : 4 * P.edge ≤ probePower P.probe v := P.power i τ hτ _ hL
  have hEdge : (S j).edge = P.edge := hMatch.2.2.1
  have hBank := P.matches_probePower hMatch
  refine ⟨hτ, ?_, ?_, fun u hu hNear => ?_⟩
  · rw [hEdge, hBank]
    exact hPower
  · rw [hEdge, hBank, P.power_taper_eq (S j) (hOuter.trans hCap)]
    exact hPower
  · change regularHeatScheduledTubeProbeRow (S j).probe (S j).cutoff u v P.H P.l P.K
    have h : regularHeatScheduledTubeProbeRow P.probe P.cutoff u v P.H P.l P.K :=
      P.margin i τ hτ _ hL u hu hNear
    unfold regularHeatScheduledTubeProbeRow QG.Canonical.BH.FractionSymbol.centre normalization at h ⊢
    rw [P.matches_weight hMatch u]
    exact h

/-- Install the supplied depthwise bank and pay its additional gate
cost on the same starts, through the final choice of polygon floor. -/
theorem exists_registeredFractionSelection_of_depth_probe_bank {J : ℝ}
    (a : Canonical.BH.Pair J) (base : Schedule) (A : ScheduleInputs)
    (F : ∀ m, RegularHeatScheduledTubeDepthProbeBudget a (registeredNativeStage a base 0) m)
    (W : ℕ → ℝ) (hW : ∀ m, 0 ≤ W m) :
    ∃ (C : StageSchedule A) (p : ℕ → ℕ) (hStart : ∀ n, C.start n = r (p n))
      (hGap : ∀ n, p n + 12 ≤ p (n + 1)),
      let s := C.installedDyadicClockSchedule base (C.dyadicDepth_spacing p hStart hGap).1
      ∀ᶠ N in atTop,
        let σ := Schedule.withPolygonFloor (withThroatThreshold a s) N
        ∃ V : RegisteredFractionInstallation a σ,
          (∀ j, (F (σ.m j)).stageMatches (V.stage j)) ∧
          ∀ᶠ j in atTop, W (σ.m j) ≤ min (r j ^ ScheduleInputs.exponent (σ.m j)) (2 * σ.band j) := by
  classical
  obtain ⟨ε, A₀, hε, hA₀, hGerms⟩ := regularFraction_scheduled_launch_germs_of_stage_prices a
  obtain ⟨η, _, hη, hInstall⟩ :=
    regularHeatScheduledTube_paid_install a ε (fun n i => (hε n i).1)
  let U := registeredNativeStage a base 0
  let width n := max (((η n false)⁻¹)^2) (((η n true)⁻¹)^2)
  let extra (m : ℕ) (b : RegularHeatScheduledTubeDepthProbeBudget a U m) :=
    max (max (A₀ m) (width m)) (max (regularFraction_depthBankCost a b.template m)
      (max (registeredLaunchProbeCost b.template) (registeredFractionProbeCost b.template)))
  let total m := max (extra m (F m)) (W m)
  obtain ⟨Q, hQ, B, hB, T, p, hStart, hGap, hBudget, hRef, hRows⟩ :=
    paid_depth_probe_rows_of_bank a base A U F total (fun m => (hW m).trans (le_max_right _ _))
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
  have hGatePaid : ∀ᶠ j in atTop, W (σ.m j) ≤
      min (r j ^ ScheduleInputs.exponent (σ.m j)) (2 * σ.band j) :=
    hRef.mono fun _ h => (le_max_right _ _).trans ((hBudget _).2.trans h.2)
  refine ⟨⟨S, hValid, fun j hj => hj₀ j (hN₀.trans (hFloor.trans hj)), hModes, hProject,
    fun j => (hData j).2.2.2, hRefFinal, ⟨base, F, hBank, hProbes.mono fun _ h => h.1⟩,
    hPair, hQuartic, ?_⟩, hBank, hGatePaid⟩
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

/-- Keep the earlier bandwidth and install the prescribed bank on the
common clock with all auxiliary stage tests and late live floors. -/
theorem exists_registeredCommonClock_of_depth_probe_bank {J : ℝ}
    (a : Canonical.BH.Pair J) (A : ScheduleInputs) (extra : StageSchedule A → ScheduleInputs)
    (early : StageSchedule A) (q : ℕ → ℕ)
    (hStart : ∀ n, early.start n = r (q n)) (hGap : ∀ n, q n + 12 ≤ q (n + 1)) :
    let base := registeredBaseClock 0 registeredClockGrowth early.regularBand
      registeredClockGrowth_slow early.regularBand_slow early.regularBand_aperture
    ∀ (F : ∀ m, RegularHeatScheduledTubeDepthProbeBudget a (registeredNativeStage a base 0) m)
      (W : ℕ → ℝ), (∀ m, 0 ≤ W m) →
      ∃ D : RegisteredClockStarts a A extra, D.early = early ∧ D.q = q ∧
        ∀ᶠ N in atTop, QG.Scalar.Microscopic.PhysicalLiveCarrier.exists_floor.choose ≤ N ∧
          let s := D.schedule N
          ∃ V : RegisteredFractionInstallation a s,
            (∀ j, (F (s.m j)).stageMatches (V.stage j)) ∧
            ∀ᶠ j in atTop, W (s.m j) ≤ min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j) := by
  intro base F W hW
  obtain ⟨late, p, hLateStart, hLateGap, hInstall⟩ :=
    exists_registeredFractionSelection_of_depth_probe_bank a base
      ((registeredReferenceInputs a early).addStages (extra early)) F W hW
  exact ⟨⟨early, q, hStart, hGap, late, p, hLateStart, hLateGap⟩, rfl, rfl,
    (eventually_ge_atTop QG.Scalar.Microscopic.PhysicalLiveCarrier.exists_floor.choose).and hInstall⟩

end QG.Scalar.Fields
