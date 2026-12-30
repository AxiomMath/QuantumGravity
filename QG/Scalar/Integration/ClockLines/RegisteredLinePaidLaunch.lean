import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarRegisteredThrough
import QG.Scalar.Integration.ClockLines.RegisteredLinePaidBank
import QG.Scalar.Integration.ClockLines.RegisteredLineExteriorPrice
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceRegisteredJetEstimate

/-! Retain the common paid probe bank through the fourth-order native collar launch. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol QG.Canonical.ClockMargins
  QG.Scalar.Fields QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
  NativeAperture NativeAntiWickCoherent NativeMeshInputSymbol
open private StageSchedule.dyadicDepth_eventually radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh
open private tubeRatio_subpower_const tubeRatio_subpower_add tubeRatio_subpower_mul
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096

/-- Data chosen before a fitted trajectory, on the same clock as the
two meeting prices. The energy cap holds on the full gate support,
including both endpoints and the reference path. -/
structure LineLaunch {J : ℝ} {a : Canonical.BH.Pair J}
    {A : ScheduleInputs} {extra : StageSchedule A → ScheduleInputs}
    (D : RegisteredClockStarts a A extra) (N : ℕ) where
  V : RegisteredFractionInstallation a (D.schedule N)
  F : ℕ → Amp → ℝ
  base : Schedule
  bank : ∀ m, RegularHeatScheduledTubeDepthProbeBudget a (registeredNativeStage a base 0) m
  matchesStage : ∀ j, (bank ((D.schedule N).m j)).stageMatches (V.stage j)
  outer : ∀ j ≥ (D.schedule N).floor,
    (bank ((D.schedule N).m j)).fixedCost ≤ 2 * (D.schedule N).band j
  exterior : ∀ j ≥ (D.schedule N).floor,
    (lineExterior_price a (bank ((D.schedule N).m j)).template).choose ≤ (D.schedule N).band j
  referencePrice : ∀ᶠ j in atTop,
    (physicalTrace_registered_jet_rapid a).choose (D.early.dyadicDepth j) ≤ (D.schedule N).band j
  prices : ∃ C : ∀ j, NativeCollarBankCostThrough 4 (V.stage j) 4,
    subpower atTop r (fun j => nativeCollarProbePrice (V.stage j)) 0 ∧
    subpower atTop r (fun j => (C j).aperture) 0 ∧
    subpower atTop r (fun j => (C j).multiplier) 0
  action : let s := D.schedule N
    ∃ (C : ∀ n : ℕ, RegularEnergyAnnularCubic units ((max 1 n : ℕ) : ℝ)⁻¹ (max 1 n : ℕ))
      (k : ℕ) (H e : ℕ → ℝ), (∀ n, 0 < e n) ∧
        ∀ j, regularEnergyGateActionGerm a (s.m j + k) (H (s.m j)) (e (s.m j))
          (V.stage j) (C (D.early.dyadicDepth j)) (F j)
  collar : NativeCollarInstallationThrough 4 a V F
  cap : let s := D.schedule N
    ∀ P : FittedPath s a, P.symbols.energy = nativeCollarFittedEnergy V.stage F →
    ∃ j₀ : ℕ, ∀ i : Bool, ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      ∀ j ≥ j₀, R * e₀ (P.z i R t) ∈ tsupport (s.χ j) →
      ∀ f : Bool, let z := native R j (regularHeatScheduledPath (referencePath a) P.z f i R t)
        Amplitude z ∧ X 0 (toEnergy units z) ∧ xNorm 0 (toEnergy units z) ≤ collar.radius j
  mismatch : let s := D.schedule N
    ∀ P : FittedPath s a, P.symbols.energy = nativeCollarFittedEnergy V.stage F →
    ∀ i, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      normAmp (toAmp units (P.z i R t - referencePath a i t)) ≤ R⁻¹ ∧
      lpNorm (fun k => toAmp units (P.z i R t - referencePath a i t) k sc) 2 volume ≤ R⁻¹
  launch : ∀ P : FittedPath (D.schedule N) a, P.symbols.energy = nativeCollarFittedEnergy V.stage F →
    Nonempty (RegisteredFractionLaunch P V)

/-- Choose the early annulus and one clock, keeping the actual bank, the
fourth-order collar and a common compact fraction cover on the same fitted energy. -/
theorem exists_lineCoveredLaunch {J : ℝ} (a : Canonical.BH.Pair J)
    (A : ScheduleInputs) (extra : StageSchedule A → ScheduleInputs) :
    ∃ D : RegisteredClockStarts a A extra,
      ∀ᶠ N in atTop, QG.Scalar.Microscopic.PhysicalLiveCarrier.exists_floor.choose ≤ N ∧
        ∃ L : LineLaunch D N, LineFractionBank a L.V.stage := by
  let cost := (physicalTrace_registered_jet_rapid a).choose
  obtain ⟨C, both, q, hStart, hGap, hEarlierPaid⟩ :=
    exists_paid_early_volumeIV_annulus (A.addStages (physicalTraceRegisteredReferenceInputs A cost))
  let early := both.leftStages
  let base := registeredBaseClock 0 registeredClockGrowth early.regularBand
    registeredClockGrowth_slow early.regularBand_slow early.regularBand_aperture
  have hm (n : ℕ) : 1 ≤ ((max 1 n : ℕ) : ℝ) := by exact_mod_cast (le_max_left 1 n)
  have hlo (n : ℕ) : 0 < ((max 1 n : ℕ) : ℝ)⁻¹ := inv_pos.mpr (zero_lt_one.trans_le (hm n))
  have hhi (n : ℕ) : ((max 1 n : ℕ) : ℝ)⁻¹ ≤ (max 1 n : ℕ) :=
    (inv_le_one_of_one_le₀ (hm n)).trans (hm n)
  obtain ⟨G, W, hW, k, H, e, ε, Jphase, M₀, α, d, R₀, hBounds, hWbounds, _, hGate⟩ :=
    exists_nativeCollarGate_launchThrough 4 a (registeredNativeStage a base 0)
      (fun _ S M => max (nativeCollarBankPriceThrough 4 S (2 * M + 2))
        (max (nativeCollarBankPriceThrough 4 S 4) (registeredTraceProbePrice S)))
  let fee n := max (W n) (2 * (lineExterior_price a (G n).template).choose)
  obtain ⟨D, hEarly, _, hInstall⟩ :=
    exists_lineCoveredBank a A extra early q hStart hGap G fee (fun n => (hW n).trans (le_max_left _ _))
  refine ⟨D, ?_⟩
  filter_upwards [hInstall] with N hN
  obtain ⟨hFloor, V, cover, hBank, hBoth⟩ := hN
  let s := D.schedule N
  have hPaid : ∀ᶠ j in atTop, W (s.m j) ≤
      min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j) :=
    (eventually_ge_atTop s.floor).mono fun j hj =>
      (le_max_left _ _).trans ((le_max_left _ _).trans (hBoth j hj))
  have hFixed (j : ℕ) (hj : s.floor ≤ j) : (G (s.m j)).fixedCost ≤ 2 * s.band j :=
    (le_max_right _ _).trans ((hBoth j hj).trans (min_le_right _ _))
  rcases (D.timing N).2.2.2.2.2.2.2 with ⟨timing⟩
  have hStep (j : ℕ) : s.m (j + 1) ≤ s.m j + 1 := by
    change (D.schedule N).m (j + 1) ≤ (D.schedule N).m j + 1
    rcases timing.steps j with h | h <;> omega
  have hHeight (j : ℕ) : s.h j ≤ max 100 (s.m j : ℝ) := le_rfl
  have hBand : s.band = early.regularBand := by
    change D.early.regularBand = early.regularBand
    rw [hEarly]
  let κ (j : ℕ) := C (early.dyadicDepth j)
  have hAnnulus : ∀ᶠ j in atTop,
      max (regularEnergyPreparedFixedAnnulusRate (κ j) 6)
        (8 / (((max 1 (early.dyadicDepth j) : ℕ) : ℝ)⁻¹)) ≤ Real.sqrt (s.band j) := by
    rw [hBand]
    exact hEarlierPaid
  obtain ⟨F, hAction, hPhase, hF⟩ :=
    hGate s hStep hHeight rfl (D.reference N 0) hPaid κ (fun j => hlo (early.dyadicDepth j))
      (fun j => hhi (early.dyadicDepth j)) hAnnulus V.stage hBank V.modes V.project
  let H' j := H (s.m j)
  let E' j := ε (s.m j)
  let C' j := Jphase (s.m j)
  let α' j := α (s.m j)
  let d' j := d (s.m j)
  let R' j := R₀ (s.m j) + s.band j
  let M' j := 2 * M₀ (s.m j) + 2
  let T j := (G (s.m j)).template
  have hMatch (j : ℕ) : RegularEnergyGateProbeMatch (T j) (V.stage j) :=
    regularEnergyGate_probeMatch_of_stageMatches _ (hBank j)
  let bank j := nativeCollarBankCostThrough 4 (T j) (M' j)
  let bank' (j : ℕ) := (bank j).installed (hMatch j)
  let price (j m : ℕ) := nativeCollarStagePrice (V.stage j) (κ j) (H' j) (E' j) (C' j)
    (α' j) (d' j) (R' j) (M' j) (bank' j).aperture (bank' j).multiplier m
  have hM (j : ℕ) : 2 ≤ M' j := by
    dsimp only [M']
    linarith only [(hBounds (s.m j)).2.2.2.2.1]
  choose B hB hBc hBs hBg hBz hBj using fun j =>
    nativeCollar_stage_extensionThrough 4 a (s.m j + k) (V.stage j) (κ j) (hlo (early.dyadicDepth j))
      (F j) (hPhase j) (hBounds (s.m j)).1 (hBounds (s.m j)).2.2.1
      (hBounds (s.m j)).2.2.2.1 (hBounds (s.m j)).2.2.2.2.2.1
      (hBounds (s.m j)).2.2.2.2.2.2.1 (hM j)
      (bank' j).apertureNonneg (bank' j).multiplierNonneg (bank' j).apertureJet (bank' j).multiplierJet
      (U := {p | NativeCollarAdmitted a (s.m j + k) (V.stage j) (κ j) (H' j) (E' j)
        (α' j) (d' j) (R' j) (M' j) p}) (fun _ hp => hp)
  have hSubpower (B : ℕ → ℝ) (hB₀ : ∀ j, 0 ≤ B j) (hBW : ∀ j, B j ≤ W (s.m j)) :
      subpower atTop r B 0 :=
    regularHeatScheduledTube_subpower_of_paid_depth s _ (hPaid.mono fun j hj =>
      ⟨hB₀ j, (hBW j).trans (hj.trans (min_le_left _ _))⟩)
  have hCap : subpower atTop r M' 0 :=
    tubeRatio_subpower_add (tubeRatio_subpower_mul (tubeRatio_subpower_const 2)
      (hSubpower (fun j => M₀ (s.m j)) (fun j => (hBounds (s.m j)).2.2.2.2.1)
        (fun j => (le_max_left _ _).trans ((le_max_right _ _).trans (hWbounds (s.m j)).1))))
      (tubeRatio_subpower_const 2)
  have hProfileSlow : subpower atTop r (fun j => registeredTraceProbePrice (V.stage j)) 0 := by
    apply hSubpower _ (fun j => registeredTraceProbePrice_nonneg (V.stage j))
    intro j
    rw [registeredTraceProbePrice_match (hMatch j)]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (hWbounds (s.m j)).2.2)
  have hSlow : ∀ m, subpower atTop r (fun j => price j m) 0 := by
    have hA (j : ℕ) := (hWbounds (s.m j)).1
    have hB (j : ℕ) := (hWbounds (s.m j)).2.1
    have hBudget (j : ℕ) : nativeCollarBankPriceThrough 4 (T j) (M' j) ≤ W (s.m j) :=
      (le_max_left _ _).trans (hWbounds (s.m j)).2.2
    have hBandSlow := (s.slow s.band (by simp)).2.1
    have hRadius : subpower atTop r R' 0 :=
      tubeRatio_subpower_add (hSubpower (fun j => R₀ (s.m j))
        (fun j => (hBounds (s.m j)).2.2.2.2.2.2.2.le)
        (fun j => (le_max_right _ _).trans (hB j))) hBandSlow
    apply nativeCollar_stage_price_subpower s V.stage κ H' E' C' α' d' R' M'
      (fun j => (bank' j).aperture) (fun j => (bank' j).multiplier)
    · intro j
      obtain ⟨hH, _, hE, _, _, ha, _, hr⟩ := hBounds (s.m j)
      exact ⟨hH, hE, ha, hM j, add_nonneg hr.le ((s.slow s.band (by simp)).2.2 j).le⟩
    · exact hSubpower H' (fun j => zero_le_one.trans (hBounds (s.m j)).1)
        (fun j => (le_max_left _ _).trans ((le_max_left _ _).trans (hA j)))
    · exact hSubpower (fun j => (E' j)⁻¹) (fun j => inv_nonneg.mpr (hBounds (s.m j)).2.2.1.le)
        (fun j => (le_max_right _ _).trans ((le_max_right _ _).trans (hA j)))
    · exact hSubpower C' (fun j => (hBounds (s.m j)).2.2.2.1)
        (fun j => (le_max_right _ _).trans ((le_max_left _ _).trans (hA j)))
    · exact hSubpower (fun j => (α' j)⁻¹) (fun j => inv_nonneg.mpr (hBounds (s.m j)).2.2.2.2.2.1.le)
        (fun j => (le_max_left _ _).trans ((le_max_left _ _).trans (hB j)))
    · exact hSubpower (fun j => (d' j)⁻¹) (fun j => inv_nonneg.mpr (hBounds (s.m j)).2.2.2.2.2.2.1.le)
        (fun j => (le_max_right _ _).trans ((le_max_left _ _).trans (hB j)))
    · exact hRadius
    · exact hCap
    · exact hSubpower (fun j => (bank' j).aperture) (fun j => (bank' j).apertureNonneg)
        (fun j => (le_max_left _ _).trans ((le_max_right _ _).trans (hBudget j)))
    · exact hSubpower (fun j => (bank' j).multiplier) (fun j => (bank' j).multiplierNonneg)
        (fun j => (le_max_right _ _).trans ((le_max_right _ _).trans (hBudget j)))
    · exact hAnnulus.mono fun j hj => (le_max_left _ _).trans hj
    · exact hSubpower (fun j => nativeCollarProbePrice (V.stage j)) (fun j => nativeCollarProbePrice_nonneg _)
        (fun j => (nativeCollarProbePrice_match (hMatch j)).trans_le ((le_max_left _ _).trans (hBudget j)))
    · exact V.rank
  refine ⟨hFloor, ⟨⟨V, F, base, G, hBank, hFixed, ?_, ?_, ?_, ?_,
    ⟨B, price, M', hB, hBc, hBs, hCap, hBz, hBj, hSlow, hProfileSlow, ?_⟩, ?_, ?_, ?_⟩, cover⟩⟩
  · intro j hj
    have hp : 2 * (lineExterior_price a (G (s.m j)).template).choose ≤ 2 * s.band j :=
      (le_max_right _ _).trans ((le_max_left _ _).trans ((hBoth j hj).trans (min_le_right _ _)))
    exact le_of_mul_le_mul_left hp (by norm_num)
  · rw [hEarly]
    filter_upwards [StageSchedule.dyadicDepth_eventually both.rightStages,
      radialDyad_tendsto.eventually both.rightStages.indexEventually] with j hd h
    change cost (both.rightStages.dyadicDepth j) ≤ s.band j
    rw [hd]
    exact ((h.2.1 _ (Nat.le_succ _)).1.2).trans (s.aperture j)
  · let C j := (nativeCollarBankCostThrough 4 (T j) 4).installed (hMatch j)
    have hCost (j : ℕ) : nativeCollarBankPriceThrough 4 (T j) 4 ≤ W (s.m j) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (hWbounds (s.m j)).2.2)
    refine ⟨C, ?_, ?_, ?_⟩
    · exact hSubpower _ (fun j => nativeCollarProbePrice_nonneg _)
        (fun j => (nativeCollarProbePrice_match (hMatch j)).trans_le ((le_max_left _ _).trans (hCost j)))
    · exact hSubpower _ (fun j => (C j).apertureNonneg)
        (fun j => (le_max_left _ _).trans ((le_max_right _ _).trans (hCost j)))
    · exact hSubpower _ (fun j => (C j).multiplierNonneg)
        (fun j => (le_max_right _ _).trans ((le_max_right _ _).trans (hCost j)))
  · refine ⟨C, k, H, e, fun n => (hBounds n).2.1, ?_⟩
    intro j
    have hDepth : D.early.dyadicDepth j = early.dyadicDepth j :=
      congrArg (fun S : StageSchedule A => S.dyadicDepth j) hEarly
    exact (congrArg (fun n => regularEnergyGateActionGerm a (s.m j + k) (H (s.m j)) (e (s.m j))
      (V.stage j) (C n) (F j)) hDepth).mpr (hAction j)
  · intro P hP
    obtain ⟨j₀, hAdmitted⟩ := nativeCollar_admitted_fit a k H ε M₀ α d R₀ _ κ V.project P (hF P hP).1
    refine ⟨j₀, fun i => ?_⟩
    filter_upwards [hAdmitted i] with R hR t ht j hj hGate f
    obtain ⟨hIn, hExt⟩ := hR t ht j hj hGate f
    exact ⟨fun x hx => hBg j _ (hIn x hx), hExt⟩
  · intro _ P hP
    obtain ⟨j₀, hCentres⟩ := (hF P hP).1
    refine ⟨j₀, fun i => ?_⟩
    filter_upwards [hCentres i] with R hR t ht j hj hGate f
    obtain ⟨hz, hX, hNorm, _⟩ := (hR t ht j hj hGate).2.2 f
    refine ⟨hz, hX, hNorm.trans ?_⟩
    change M₀ (s.m j) ≤ 2 * M₀ (s.m j) + 2
    linarith only [(hBounds (s.m j)).2.2.2.2.1]
  · intro _ P hP i
    filter_upwards [(hF P hP).2 i] with R hR t ht
    exact ⟨(hR t ht).1, (hR t ht).2.1⟩
  · exact fun P hP => regularRegisteredFractionLaunch_of_amplitude V P (hF P hP).2

/-- The paid launch, forgetting the preassigned fraction cover. -/
theorem exists_linePaidLaunch {J : ℝ} (a : Canonical.BH.Pair J)
    (A : ScheduleInputs) (extra : StageSchedule A → ScheduleInputs) :
    ∃ D : RegisteredClockStarts a A extra,
      ∀ᶠ N in atTop, QG.Scalar.Microscopic.PhysicalLiveCarrier.exists_floor.choose ≤ N ∧
        Nonempty (LineLaunch D N) := by
  obtain ⟨D, launch⟩ := exists_lineCoveredLaunch a A extra
  exact ⟨D, launch.mono fun _ h => ⟨h.1, ⟨h.2.choose⟩⟩⟩

end QG.Scalar.Integration.RegisteredClockBlocks
