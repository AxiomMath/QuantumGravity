import QG.Scalar.Integration.Calibration.CalibrationSchedule

/-! Use the installed common stage starts as the calibration ladder. -/

noncomputable section
open Filter

namespace QG.Scalar.Integration.StageSchedule
open QG.ScalarModel QG.Canonical.BH.Calibration

/-- Every fixed-stage calibration predicate present in the common design
holds throughout the prefix and at the next meeting stage. -/
theorem calibrationBudget_atIndex {A : ScheduleInputs} (S : StageSchedule A)
    (P : ℕ → ℝ → Prop) (hP : ∀ j r, A.test j r → A.overlap j r → P j r) :
    ∀ᶠ r in atTop, ∀ j ≤ S.calibrationLadder.index r + 1, P j r := by
  filter_upwards [S.indexEventually] with r hr j hj
  exact hP _ _ (hr.2.1 j hj).1 (hr.2.1 j hj).2

/-- Any envelope already charged to the common design remains subpower
through the successor look-ahead. The envelope is evaluated at the same
physical radius as the overlap test. -/
theorem calibrationCost_atIndex {A : ScheduleInputs} (S : StageSchedule A)
    (C : ℕ → ℝ → ℝ) (hC : ∀ j r, |C j r| ≤ |A.cost j r|) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ j ≤ S.calibrationLadder.index r + 1, |C j r| ≤ r ^ ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  filter_upwards [S.indexEventually, S.indexTop.eventually_ge_atTop N] with r hr hi j hj
  have hLarge : 1 / ε < (S.index r : ℝ) + 16 :=
    hN.trans_le ((Nat.cast_le.mpr hi).trans (le_add_of_nonneg_right (by norm_num)))
  have hNonneg : 0 ≤ (S.index r : ℝ) := Nat.cast_nonneg _
  have hBase : 1 ≤ (S.index r : ℝ) + 16 := by linarith only [hNonneg]
  have hExponent : ScheduleInputs.exponent (S.index r) ≤ ε := by
    unfold ScheduleInputs.exponent
    apply (div_le_iff₀ (by positivity)).mpr
    have hProd := (div_lt_iff₀ hε).mp hLarge
    have hSquare : (S.index r : ℝ) + 16 ≤ ((S.index r : ℝ) + 16)^2 := by nlinarith
    linarith only [hProd, mul_le_mul_of_nonneg_right hSquare hε.le]
  exact (hC j r).trans ((hr.2.2.2.1 j hj).trans (Real.rpow_le_rpow_of_exponent_le hr.1 hExponent))

end QG.Scalar.Integration.StageSchedule
