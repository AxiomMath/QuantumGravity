import QG.Scalar.BlackHoles.Records.Release.ReleasedPromptMoment
import QG.Scalar.Integration.Calibration.CalibrationSchedule

/-! Pay all time moments of the physical prompt on the same slowly
growing lists that determine the front. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Scalar.Barriers QG.Scalar.Integration

namespace QG.Scalar.Records

/-- The extra two derivatives absorb the coherent gain and leave a
power to spare. The list test includes all earlier lists, so both
continuations can use the same bound. -/
def releasePromptTest (menu : ℕ → Finset Wave) (n : ℕ) (u : ℝ) : Prop :=
  ∀ m ∈ Finset.range (n+1), ∀ g ∈ menu m, ∀ k ∈ Finset.range (n+1),
    2 ^ (2*(k+2)) * apertureWaveEnergy (iteratedDeriv (k+2) g) ≤ u

theorem releasePromptTest_eventually (menu : ℕ → Finset Wave) (n : ℕ) :
    ∀ᶠ u in atTop, releasePromptTest menu n u := by
  unfold releasePromptTest
  exact (eventually_all_finset _).mpr fun m _ =>
    (eventually_all_finset _).mpr fun g _ =>
      (eventually_all_finset _).mpr fun k _ => eventually_ge_atTop _

/-- Add the prompt test before selecting starts, retaining the base
tests and the original bandwidth. All moment orders become available
uniformly in the dyad, including the next stage. -/
theorem exists_releasePromptSchedule {A : ScheduleInputs} (S : StageSchedule A)
    (pace : ℕ → ℕ) (menu : ℕ → Finset Wave) :
    ∃ T : StageSchedule (S.withTests pace (releasePromptTest menu)
      (releasePromptTest_eventually menu)),
      (∀ᶠ u in atTop, pace (T.index u) ≤ S.index u ∧
        ∀ n ≤ T.index u + 1, A.test n u ∧ A.overlap n u ∧ releasePromptTest menu n u) ∧
      ∀ k : ℕ, ∀ᶠ j in atTop, ∀ m ≤ T.index (r j) + 1, ∀ g ∈ menu m,
        2 ^ (2*(k+2)) * apertureWaveEnergy (iteratedDeriv (k+2) g) ≤ r j := by
  obtain ⟨T,hT⟩ := S.existsCalibrationRefinement pace _ (releasePromptTest_eventually menu)
  refine ⟨T, hT, fun k => ?_⟩
  have hr : Tendsto r atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hr.eventually hT, (T.indexTop.comp hr).eventually_ge_atTop k] with j hj hk
  intro m hm g hg
  have hk' : k ≤ T.index (r j) := hk
  exact (hj.2 (T.index (r j)+1) le_rfl).2.2 m (Finset.mem_range.mpr (by omega))
    g hg k (Finset.mem_range.mpr (by omega))

end QG.Scalar.Records
