import QG.Scalar.Integration.Operations.ScheduleRefinement
import QG.Canonical.BlackHoles.Composite

/-! Use the selected schedule for the common calibration epoch. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Integration
open ScalarModel Canonical.BH

variable {A : ScheduleInputs} (S : StageSchedule A)

/-- The calibration depth uses the same monotone stage index and bandwidth.
When a slower scale is needed, apply this to the later stage schedule. -/
def StageSchedule.calibrationLadder : Calibration.Ladder where
  index := S.index
  increasing := S.indexMonotone
  tends := S.indexTop
  slow := S.indexSubpower

/-- A calibration test already included in a stage is valid across the
entire selected prefix and its successor at the same physical radius. -/
theorem StageSchedule.calibrationPrefix {P : ℕ → ℝ → Prop}
    (h : ∀ n R, A.test n R → P n R) :
    ∀ᶠ R in atTop, ∀ n ≤ S.calibrationLadder.index R + 1, P n R :=
  S.indexEventually.mono fun R hR n hn => h n R (hR.2.1 n hn).1

/-- When a calibration budget requires a slower choice, retain the original
bandwidth and verify the original and new tests on the later index. -/
theorem StageSchedule.existsCalibrationRefinement (pace : ℕ → ℕ)
    (test : ℕ → ℝ → Prop) (hTest : ∀ n, ∀ᶠ R in atTop, test n R) :
    ∃ T : StageSchedule (S.withTests pace test hTest),
      ∀ᶠ R in atTop, pace (T.calibrationLadder.index R) ≤ S.calibrationLadder.index R ∧
        ∀ n ≤ T.calibrationLadder.index R + 1, A.test n R ∧ A.overlap n R ∧ test n R := by
  obtain ⟨T⟩ := existsSchedule (S.withTests pace test hTest)
  exact ⟨T, S.withTests_eventually pace T⟩

/-- Test both continuations at the same stage, on a growing compact date
interval and with a decreasing error budget. -/
def calibrationEnergyTest {c : Constants} {x : Realized c} {w : Field x}
    {P : Bool → ScalarModel.BH.Shape} {δ J : ℝ} {g : ∀ i, ScalarModel.BH.Geometry (P i) δ}
    {B : ∀ i, Continuation (g i) J} {p : ScalarModel.BH.Composite.Prior}
    (control : ∀ i a n, Calibration.Control p w (B i) a n) (n : ℕ) (R : ℝ) : Prop :=
  ∀ i, ∀ a ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1),
    Calibration.physical (control i a n) R ∧
      |Calibration.energyError (control i a n) R| ≤ 1 / ((n : ℝ) + 1)

/-- The two fixed-stage estimates produce the simultaneous test at the
prescribed dates and tolerance. -/
theorem calibrationEnergyTest_eventually {c : Constants} {x : Realized c} {w : Field x}
    {P : Bool → ScalarModel.BH.Shape} {δ J : ℝ} {g : ∀ i, ScalarModel.BH.Geometry (P i) δ}
    {B : ∀ i, Continuation (g i) J} {p : ScalarModel.BH.Composite.Prior}
    (control : ∀ i a n, Calibration.Control p w (B i) a n) (n : ℕ)
    (h : ∀ i, ∀ K : Set ℝ, IsCompact K → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ a ∈ K,
      Calibration.physical (control i a n) R ∧ |Calibration.energyError (control i a n) R| ≤ ε) :
    ∀ᶠ R in atTop, calibrationEnergyTest control n R :=
  eventually_all.mpr fun i => h i _ isCompact_Icc _ (by positivity)

/-- A single refinement supports the physical preparation and energy
limit on both calibrations, uniformly on each compact date set. The old
bandwidth, overlap tests, and arbitrary additional stage tests transfer
to the refinement. -/
theorem StageSchedule.exists_pairedCalibrationRefinement {c : Constants} {x : Realized c} {w : Field x}
    {P : Bool → ScalarModel.BH.Shape} {δ J : ℝ} {g : ∀ i, ScalarModel.BH.Geometry (P i) δ}
    {B : ∀ i, Continuation (g i) J} {p : ScalarModel.BH.Composite.Prior}
    (control : ∀ i a n, Calibration.Control p w (B i) a n) (pace : ℕ → ℕ)
    (test : ℕ → ℝ → Prop) (hTest : ∀ n, ∀ᶠ R in atTop,
      test n R ∧ calibrationEnergyTest control n R) :
    ∃ T : StageSchedule (S.withTests pace (fun n R => test n R ∧ calibrationEnergyTest control n R) hTest),
      (∀ᶠ R in atTop, pace (T.calibrationLadder.index R) ≤ S.calibrationLadder.index R ∧
        ∀ n ≤ T.calibrationLadder.index R + 1, A.test n R ∧ A.overlap n R ∧ test n R) ∧
      ∀ K : Set ℝ, IsCompact K → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ i, ∀ a ∈ K,
        let D := control i a (T.calibrationLadder.index R)
        Calibration.physical D R ∧ |Calibration.energyError D R| ≤ ε := by
  obtain ⟨T, hT⟩ := S.existsCalibrationRefinement pace _ hTest
  refine ⟨T, hT.mono (fun R hR => ⟨hR.1, fun n hn => ?_⟩), ?_⟩
  · obtain ⟨hOld, hOverlap, hAdded, _⟩ := hR.2 n hn
    exact ⟨hOld, hOverlap, hAdded⟩
  intro K hK ε hε
  obtain ⟨L, hL⟩ := hK.bddBelow
  obtain ⟨U, hU⟩ := hK.bddAbove
  obtain ⟨N, hN⟩ := exists_nat_ge (max (-L) (max U ε⁻¹))
  filter_upwards [hT, T.indexTop.eventually_ge_atTop N] with R hR hIndex
  intro i a ha
  let n := T.calibrationLadder.index R
  have hB : max (-L) (max U ε⁻¹) ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hIndex)
  have hd : a ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
    have hLow := (le_max_left (-L) (max U ε⁻¹)).trans hB
    have hHigh := ((le_max_left U ε⁻¹).trans (le_max_right (-L) _)).trans hB
    exact ⟨by linarith only [hLow, hL ha], by linarith only [hHigh, hU ha]⟩
  have hTol : 1 / ((n : ℝ) + 1) ≤ ε := by
    have hInv := ((le_max_right U ε⁻¹).trans (le_max_right (-L) _)).trans hB
    have hInv' : ε⁻¹ ≤ (n : ℝ) + 1 := hInv.trans (le_add_of_nonneg_right zero_le_one)
    have hProd : 1 ≤ ((n : ℝ) + 1) * ε := (inv_le_iff_one_le_mul₀ hε).mp hInv'
    rw [mul_comm] at hProd
    exact (div_le_iff₀ (by positivity)).mpr hProd
  obtain ⟨hPhysical, hEnergy⟩ := (hR.2 n (Nat.le_succ n)).2.2.2 i a hd
  exact ⟨hPhysical, hEnergy.trans hTol⟩

end QG.Scalar.Integration
