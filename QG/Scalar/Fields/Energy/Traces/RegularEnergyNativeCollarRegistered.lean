import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarGrowth
import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarBank
import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarLaunch
import QG.Scalar.Fields.Energy.Traces.RegularEnergyRegisteredTraceProbePrice
import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateRegisteredLaunch

/-! Register the native energy collar on exactly the common full-gate bank. -/

noncomputable section

open Filter Metric Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol QG.Canonical.ClockMargins
  QG.Scalar.Integration QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
  NativeAperture NativeAntiWickCoherent NativeMeshInputSymbol
open ScalarModel.BH (Schedule r units activation e₀)
open private tubeRatio_subpower_const tubeRatio_subpower_add tubeRatio_subpower_mul
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth
open private energy_translate from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeMeshEnergy
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096

variable {s : Schedule}

def nativeCollarProjectedLabel {j : ℕ} (S : Stage s j) (z : Amp) :
    NativeCollarEnergySpace S :=
  nativeCollarEnergyCoordinates S (projectCoefficients S (label S.modes z))

def nativeCollarLiteralQuotient {j : ℕ} (S : Stage s j) (F : Amp → ℝ) :
    NativeCollarEnergySpace S → ℝ :=
  fun q => regularEnergyLocalQuotient S.probe S.cutoff F (regularEnergyNativeFree S)
    (amplitude S (nativeCollarDecode S q))

def nativeCollarFittedEnergy (S : ∀ j, Stage s j) (F : ℕ → Amp → ℝ) : ℕ → Amp → ℝ :=
  fun j => regularNativeEnergySymbol (S j).probe (regularEnergyNativeFree (S j))
    (regularEnergyLocalQuotient (S j).probe (S j).cutoff (F j) (regularEnergyNativeFree (S j))) (S j).project

/-- At every originally active projected translate, both paths get the
literal local quotient germ on the entire projected energy space. -/
def NativeCollarFitGerm {J : ℝ} {a : QG.Canonical.BH.Pair J}
    (P : FittedPath s a) (S : ∀ j, Stage s j) (F : ℕ → Amp → ℝ)
    (B : ∀ j, NativeCollarEnergySpace (S j) → ℝ) : Prop :=
  ∃ j₀ : ℕ, ∀ i : Bool, ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
    ∀ j ≥ j₀, R * e₀ (P.z i R t) ∈ tsupport (s.χ j) →
    ∀ (f : Bool) (x : Space3),
      let z := DS.translate x (native R j (regularHeatScheduledPath (referencePath a) P.z f i R t))
      (S j).edge < probePower (S j).probe ((S j).project z) →
      B j =ᶠ[𝓝 (nativeCollarProjectedLabel (S j) z)] nativeCollarLiteralQuotient (S j) (F j)

/-- The same quotient germ across the whole compact spatial strip and
strict inactivity of the original probe on its exterior. -/
def NativeCollarFullFitGerm {J : ℝ} {a : QG.Canonical.BH.Pair J}
    (P : FittedPath s a) (S : ∀ j, Stage s j) (F : ℕ → Amp → ℝ)
    (B : ∀ j, NativeCollarEnergySpace (S j) → ℝ) : Prop :=
  ∃ j₀ : ℕ, ∀ i : Bool, ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
    ∀ j ≥ j₀, R * e₀ (P.z i R t) ∈ tsupport (s.χ j) →
    ∀ f : Bool,
      let z := native R j (regularHeatScheduledPath (referencePath a) P.z f i R t)
      (∀ x ∈ closedBall (0 : Space3) (s.band j),
        B j =ᶠ[𝓝 (nativeCollarProjectedLabel (S j) (DS.translate x z))]
          nativeCollarLiteralQuotient (S j) (F j)) ∧
      ∀ x ∉ closedBall (0 : Space3) (s.band j),
        probePower (S j).probe ((S j).project (DS.translate x z)) ≤ (S j).edge / 2

/-- The original gate centres satisfy the energy-metric admission test.
The energy cap uses the actual projection bound, uniformly down to zero frequency. -/
theorem nativeCollar_admitted_fit {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (k : ℕ) (H ε M₀ α d R₀ : ℕ → ℝ) (S : ∀ j, Stage s j)
    {lo hi : ℕ → ℝ} (D : ∀ j, RegularEnergyAnnularCubic units (lo j) (hi j))
    (hProj : ∀ j, (S j).project = nativeRadialPhysicalProject s j)
    (P : FittedPath s a) (hP : NativeCollarGateCentres a k H ε M₀ α d R₀ s S D P) :
    ∃ j₀ : ℕ, ∀ i : Bool, ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      ∀ j ≥ j₀, R * e₀ (P.z i R t) ∈ tsupport (s.χ j) →
      ∀ f : Bool,
        let z := native R j (regularHeatScheduledPath (referencePath a) P.z f i R t)
        (∀ x ∈ closedBall (0 : Space3) (s.band j),
          NativeCollarAdmitted a (s.m j + k) (S j) (D j) (H (s.m j)) (ε (s.m j)) (α (s.m j))
            (d (s.m j)) (R₀ (s.m j) + s.band j) (2 * M₀ (s.m j) + 2)
            (nativeCollarProjectedLabel (S j) (DS.translate x z))) ∧
        ∀ x ∉ closedBall (0 : Space3) (s.band j),
          probePower (S j).probe ((S j).project (DS.translate x z)) ≤ (S j).edge / 2 := by
  obtain ⟨j₀, hP⟩ := hP
  refine ⟨j₀, fun i => ?_⟩
  filter_upwards [hP i] with R hR t ht j hj hGate f
  obtain ⟨hDate, hL, hData⟩ := hR t ht j hj hGate
  obtain ⟨hz, hX, hBound, hExt, hCollar⟩ := hData f
  refine ⟨fun x hx => ?_, hExt⟩
  let z := DS.translate x (native R j (regularHeatScheduledPath (referencePath a) P.z f i R t))
  obtain ⟨hNear, hAp⟩ := hCollar x hx
  let p := projectCoefficients (S j) (label (S j).modes z)
  have hEq : amplitude (S j) p = (S j).project z := rfl
  have hEtrans : X 0 (toEnergy units z) := by
    dsimp only [z]
    rw [energy_translate]
    exact X_translate hX _
  have hCap := (nativeRadialPhysicalProject_toEnergy_le s j 0 (amplitude_translated hz x) hEtrans).2
  rw [← hProj j, ← hEq] at hCap
  rw [← nativeCollarEnergyCoordinates_norm] at hCap
  have hTrans : xNorm 0 (toEnergy units z) ≤ M₀ (s.m j) := by
    dsimp only [z]
    rw [energy_translate, xNorm_translate]
    exact hBound
  have hDecode : nativeCollarDecode (S j) (nativeCollarProjectedLabel (S j) z) = p :=
    (nativeCollarEnergyCoordinates (S j)).symm_apply_apply p
  refine ⟨?_, ⟨i, ⟨_, hDate⟩, R / r j, x, hL, ?_⟩, ?_⟩
  · change ‖nativeCollarEnergyCoordinates (S j) p‖ ≤ 2 * M₀ (s.m j) + 2 - 1
    calc
      _ ≤ 2 * xNorm 0 (toEnergy units z) := by simpa only [pow_zero, mul_one] using hCap
      _ ≤ 2 * M₀ (s.m j) := mul_le_mul_of_nonneg_left hTrans (by norm_num)
      _ ≤ _ := by linarith
  · change xNorm 6 (nativeCollarPrepared (S j) (D j) (R / r j) x
        (nativeCollarDecode (S j) (nativeCollarProjectedLabel (S j) z)) - _) < _
    rw [hDecode]
    exact hNear
  · intro q hq
    apply hAp (nativeCollarDecode (S j) q)
    change xNorm 0 (toEnergy units (amplitude (S j) (nativeCollarDecode (S j) q) -
      amplitude (S j) p)) < α (s.m j) / 2
    rw [← hDecode, nativeCollar_energy_dist]
    exact hq

/-- The same registered installation with a compact, order-three energy
extension and subpower derivative prices at all fixed orders used here. -/
structure NativeCollarInstallation {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (V : RegisteredFractionInstallation a s) (F : ℕ → Amp → ℝ) where
  extension : ∀ j, NativeCollarEnergySpace (V.stage j) → ℝ
  price : ℕ → ℕ → ℝ
  radius : ℕ → ℝ
  smooth : ∀ j, ContDiff ℝ 3 (extension j)
  compact : ∀ j, HasCompactSupport (extension j)
  support : ∀ j, tsupport (extension j) ⊆ closedBall 0 (radius j)
  radius_slow : subpower atTop r radius 0
  inactive : ∀ j m, m ≤ 3 → ∀ p, nativeCollarPower (V.stage j) p ≤ (V.stage j).edge →
    iteratedFDeriv ℝ m (extension j) p = 0
  bound : ∀ j m, m ≤ 3 → ∀ p, ‖iteratedFDeriv ℝ m (extension j) p‖ ≤ price j m
  slow : ∀ m, subpower atTop r (fun j => price j m) 0
  profileSlow : subpower atTop r (fun j => registeredTraceProbePrice (V.stage j)) 0
  fullGerm : ∀ P : FittedPath s a, P.symbols.energy = nativeCollarFittedEnergy V.stage F →
    NativeCollarFullFitGerm P V.stage F extension

/-- The original active-label germ follows from the strip and exterior data. -/
theorem NativeCollarInstallation.germ {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {V : RegisteredFractionInstallation a s} {F : ℕ → Amp → ℝ}
    (B : NativeCollarInstallation a V F) (P : FittedPath s a)
    (hP : P.symbols.energy = nativeCollarFittedEnergy V.stage F) :
    NativeCollarFitGerm P V.stage F B.extension := by
  obtain ⟨j₀, h⟩ := B.fullGerm P hP
  refine ⟨j₀, fun i => ?_⟩
  filter_upwards [h i] with R hR t ht j hj hGate f x z hActive
  obtain ⟨hIn, hExt⟩ := hR t ht j hj hGate f
  apply hIn x
  by_contra hOut
  have hOff := hExt x hOut
  linarith only [hOff, hActive, (V.stage j).edgePositive]

/-- Install the common probe bank and the selected action exactly as in the
ordinary full-gate launch. The extra costs are fixed before the common starts. -/
theorem exists_registeredNativeCollarLaunch {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (A : ScheduleInputs) (extra : StageSchedule A → ScheduleInputs)
    (early : StageSchedule A) (q : ℕ → ℕ)
    (hStart : ∀ n, early.start n = r (q n)) (hGap : ∀ n, q n + 12 ≤ q (n + 1))
    (C : ∀ n : ℕ, RegularEnergyAnnularCubic units ((max 1 n : ℕ) : ℝ)⁻¹ (max 1 n : ℕ))
    (hEarlierPaid : ∀ᶠ j in atTop,
      max (regularEnergyPreparedFixedAnnulusRate (C (early.dyadicDepth j)) 6)
        (8 / (((max 1 (early.dyadicDepth j) : ℕ) : ℝ)⁻¹)) ≤ Real.sqrt (early.regularBand j)) :
    ∃ (D : RegisteredClockStarts a A extra) (k : ℕ) (H e : ℕ → ℝ),
      D.early = early ∧ D.q = q ∧ (∀ n, 0 < e n) ∧
      ∀ᶠ N in atTop, QG.Scalar.Microscopic.PhysicalLiveCarrier.exists_floor.choose ≤ N ∧
        let s := D.schedule N
        ∃ (V : RegisteredFractionInstallation a s) (F : ℕ → Amp → ℝ),
          (∀ j, regularEnergyGateActionGerm a (s.m j + k) (H (s.m j)) (e (s.m j))
            (V.stage j) (C (early.dyadicDepth j)) (F j)) ∧
          Nonempty (NativeCollarInstallation a V F) ∧
          ∀ P : FittedPath s a, P.symbols.energy = nativeCollarFittedEnergy V.stage F →
            Nonempty (RegisteredFractionLaunch P V) := by
  let base := registeredBaseClock 0 registeredClockGrowth early.regularBand
    registeredClockGrowth_slow early.regularBand_slow early.regularBand_aperture
  have hm (n : ℕ) : 1 ≤ ((max 1 n : ℕ) : ℝ) := by exact_mod_cast (le_max_left 1 n)
  have hlo (n : ℕ) : 0 < ((max 1 n : ℕ) : ℝ)⁻¹ := inv_pos.mpr (zero_lt_one.trans_le (hm n))
  have hhi (n : ℕ) : ((max 1 n : ℕ) : ℝ)⁻¹ ≤ (max 1 n : ℕ) :=
    (inv_le_one_of_one_le₀ (hm n)).trans (hm n)
  obtain ⟨G, W, hW, k, H, e, ε, J₃, M₀, α, d, R₀, hBounds, hWbounds, _, hGate⟩ :=
    exists_nativeCollarGate_launch a (registeredNativeStage a base 0)
      (fun _ S M => max (nativeCollarBankPrice S (2 * M + 2)) (registeredTraceProbePrice S))
  obtain ⟨D, hEarly, hq, hInstall⟩ :=
    exists_registeredCommonClock_of_depth_probe_bank a A extra early q hStart hGap G W hW
  refine ⟨D, k, H, e, hEarly, hq, fun n => (hBounds n).2.1, ?_⟩
  filter_upwards [hInstall] with N hN
  obtain ⟨hFloor, V, hBank, hPaid⟩ := hN
  let s := D.schedule N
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
  let C' j := J₃ (s.m j)
  let α' j := α (s.m j)
  let d' j := d (s.m j)
  let R' j := R₀ (s.m j) + s.band j
  let M' j := 2 * M₀ (s.m j) + 2
  let T j := (G (s.m j)).template
  have hMatch (j : ℕ) : RegularEnergyGateProbeMatch (T j) (V.stage j) :=
    regularEnergyGate_probeMatch_of_stageMatches _ (hBank j)
  let bank j := nativeCollarBankCost (T j) (M' j)
  let bank' (j : ℕ) := (bank j).installed (hMatch j)
  let price (j m : ℕ) := nativeCollarStagePrice (V.stage j) (κ j) (H' j) (E' j) (C' j)
    (α' j) (d' j) (R' j) (M' j) (bank' j).aperture (bank' j).multiplier m
  have hM (j : ℕ) : 2 ≤ M' j := by
    dsimp only [M']
    linarith only [(hBounds (s.m j)).2.2.2.2.1]
  choose B hB hBc hBs hBg hBz hBj using fun j =>
    nativeCollar_stage_extension a (s.m j + k) (V.stage j) (κ j) (hlo (early.dyadicDepth j))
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
    exact (le_max_right _ _).trans (hWbounds (s.m j)).2.2
  have hSlow : ∀ m, subpower atTop r (fun j => price j m) 0 := by
    have hA (j : ℕ) := (hWbounds (s.m j)).1
    have hB (j : ℕ) := (hWbounds (s.m j)).2.1
    have hBudget (j : ℕ) : nativeCollarBankPrice (T j) (M' j) ≤ W (s.m j) :=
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
  refine ⟨hFloor, V, F, hAction, ⟨⟨B, price, M', hB, hBc, hBs, hCap, hBz, hBj, hSlow, hProfileSlow, ?_⟩⟩, ?_⟩
  · intro P hP
    obtain ⟨j₀, hAdmitted⟩ := nativeCollar_admitted_fit a k H ε M₀ α d R₀ _ κ V.project P (hF P hP).1
    refine ⟨j₀, fun i => ?_⟩
    filter_upwards [hAdmitted i] with R hR t ht j hj hGate f
    obtain ⟨hIn, hExt⟩ := hR t ht j hj hGate f
    exact ⟨fun x hx => hBg j _ (hIn x hx), hExt⟩
  · exact fun P hP => regularRegisteredFractionLaunch_of_amplitude V P (hF P hP).2

end QG.Scalar.Fields
