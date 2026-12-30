import QG.Scalar.Fields.Energy.Traces.RegularEnergyEarlyAnnulusPayment
import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateLaunch
import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateRegisteredBank
import QG.Scalar.Fields.Energy.Traces.RegularRegisteredLaunch

/-! The fitted energy and the launch fraction on the same registered probe bank. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
  QG.Canonical.ClockMargins QG.Scalar.Integration

set_option maxHeartbeats 2100000

/-- Select the full-gate probes before the common starts. At each sufficiently late
polygon floor, the energy fit and the launch fraction use the same stage projection
and probe bank. The fitted path consumes exactly the chosen energy symbols. -/
theorem exists_registeredFullGateLaunch {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (A : ScheduleInputs) (extra : StageSchedule A → ScheduleInputs)
    (early : StageSchedule A) (q : ℕ → ℕ)
    (hStart : ∀ n, early.start n = r (q n)) (hGap : ∀ n, q n + 12 ≤ q (n + 1))
    (C : ∀ n : ℕ, RegularEnergyAnnularCubic units ((max 1 n : ℕ) : ℝ)⁻¹ (max 1 n : ℕ))
    (hEarlierPaid : ∀ᶠ j in atTop,
      max (regularEnergyPreparedFixedAnnulusRate (C (early.dyadicDepth j)) 6)
        (8 / (((max 1 (early.dyadicDepth j) : ℕ) : ℝ)⁻¹)) ≤ Real.sqrt (early.regularBand j)) :
    ∃ (D : RegisteredClockStarts a A extra) (k : ℕ) (H ε : ℕ → ℝ),
      D.early = early ∧ D.q = q ∧ (∀ n, 0 < ε n) ∧
      ∀ᶠ N in atTop, QG.Scalar.Microscopic.PhysicalLiveCarrier.exists_floor.choose ≤ N ∧
        let s := D.schedule N
        ∃ (V : RegisteredFractionInstallation a s) (F : ℕ → Amp → ℝ),
          (∀ j, regularEnergyGateActionGerm a (s.m j + k) (H (s.m j)) (ε (s.m j))
            (V.stage j) (C (early.dyadicDepth j)) (F j)) ∧
          let energy (j : ℕ) := regularNativeEnergySymbol (V.stage j).probe
            (regularEnergyNativeFree (V.stage j))
            (regularEnergyLocalQuotient (V.stage j).probe (V.stage j).cutoff (F j)
              (regularEnergyNativeFree (V.stage j))) (V.stage j).project
          ∀ (P : FittedPath s a), P.symbols.energy = energy →
            Nonempty (RegisteredFractionLaunch P V) := by
  let base := registeredBaseClock 0 registeredClockGrowth early.regularBand
    registeredClockGrowth_slow early.regularBand_slow early.regularBand_aperture
  have hm (n : ℕ) : 1 ≤ ((max 1 n : ℕ) : ℝ) := by
    exact_mod_cast (le_max_left 1 n)
  have hlo (n : ℕ) : 0 < ((max 1 n : ℕ) : ℝ)⁻¹ :=
    inv_pos.mpr (zero_lt_one.trans_le (hm n))
  have hhi (n : ℕ) : ((max 1 n : ℕ) : ℝ)⁻¹ ≤ (max 1 n : ℕ) :=
    (inv_le_one_of_one_le₀ (hm n)).trans (hm n)
  obtain ⟨G, W, hW, k, H, ε, hε, _, hGate⟩ :=
    exists_regularEnergyGate_launch a (registeredNativeStage a base 0)
  obtain ⟨D, hEarly, hq, hInstall⟩ :=
    exists_registeredCommonClock_of_depth_probe_bank a A extra early q hStart hGap G W hW
  refine ⟨D, k, H, ε, hEarly, hq, hε, ?_⟩
  filter_upwards [hInstall] with N hN
  obtain ⟨hN, V, hBank, hPaid⟩ := hN
  let s := D.schedule N
  rcases (D.timing N).2.2.2.2.2.2.2 with ⟨B⟩
  have hStep (j : ℕ) : s.m (j + 1) ≤ s.m j + 1 := by
    change (D.schedule N).m (j + 1) ≤ (D.schedule N).m j + 1
    rcases B.steps j with h | h <;> omega
  have hHeight (j : ℕ) : s.h j ≤ max 100 (s.m j : ℝ) := le_rfl
  have hBand : s.band = early.regularBand := by
    change D.early.regularBand = early.regularBand
    rw [hEarly]
  obtain ⟨F, hAction, hF⟩ :=
    hGate s hStep hHeight rfl (D.reference N 0) hPaid (fun j => C (early.dyadicDepth j))
      (fun j => hlo (early.dyadicDepth j)) (fun j => hhi (early.dyadicDepth j))
      (by rw [hBand]; exact hEarlierPaid) V.stage hBank V.modes V.project
  exact ⟨hN, V, F, hAction, fun P hP => regularRegisteredFractionLaunch_of_amplitude V P (hF P hP)⟩

/-- Select the earlier starts and the fixed-annulus inverse together, before
installing the common full energy gate and launch fraction. -/
theorem exists_paid_registeredFullGateLaunch {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (A : ScheduleInputs) (extra : StageSchedule A → ScheduleInputs) :
    ∃ (C : ∀ n : ℕ, RegularEnergyAnnularCubic units ((max 1 n : ℕ) : ℝ)⁻¹ (max 1 n : ℕ))
      (D : RegisteredClockStarts a A extra) (k : ℕ) (H ε : ℕ → ℝ),
      (∀ n, 0 < ε n) ∧
      (∀ᶠ j in atTop,
        max (regularEnergyPreparedFixedAnnulusRate (C (D.early.dyadicDepth j)) 6)
          (8 / (((max 1 (D.early.dyadicDepth j) : ℕ) : ℝ)⁻¹)) ≤
            Real.sqrt (D.early.regularBand j)) ∧
      ∀ᶠ N in atTop, QG.Scalar.Microscopic.PhysicalLiveCarrier.exists_floor.choose ≤ N ∧
        let s := D.schedule N
        ∃ (V : RegisteredFractionInstallation a s) (F : ℕ → Amp → ℝ),
          (∀ j, regularEnergyGateActionGerm a (s.m j + k) (H (s.m j)) (ε (s.m j))
            (V.stage j) (C (D.early.dyadicDepth j)) (F j)) ∧
          let energy (j : ℕ) := regularNativeEnergySymbol (V.stage j).probe
            (regularEnergyNativeFree (V.stage j))
            (regularEnergyLocalQuotient (V.stage j).probe (V.stage j).cutoff (F j)
              (regularEnergyNativeFree (V.stage j))) (V.stage j).project
          ∀ (P : FittedPath s a), P.symbols.energy = energy →
            Nonempty (RegisteredFractionLaunch P V) := by
  obtain ⟨C, early, q, hStart, hGap, hPaid⟩ := exists_paid_early_volumeIV_annulus A
  obtain ⟨D, k, H, ε, hEarly, _, hε, hGate⟩ :=
    exists_registeredFullGateLaunch a A extra early q hStart hGap C hPaid
  refine ⟨C, D, k, H, ε, hε, ?_, ?_⟩
  · filter_upwards [hPaid] with j hj
    rw [hEarly]
    exact hj
  · filter_upwards [hGate] with N hN
    obtain ⟨hN, V, F, hAction, hLaunch⟩ := hN
    refine ⟨hN, V, F, ?_, hLaunch⟩
    intro j
    rw [hEarly]
    exact hAction j

end QG.Scalar.Fields
