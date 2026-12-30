import QG.Scalar.Geometry.CalibrationNative.NativeLaunchPlacedGerms
import QG.Scalar.Geometry.Radial.Mesh.RadialActivationDates
import QG.Scalar.Integration.Operations.ScheduledReferenceActivation

/-! The selected overlap widths are charged before the dyadic starts. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry NativeCoefficientPlacedCover NativeRadialRatio NativeAperture
open QG.Scalar.Integration
open private depth_four_le from QG.Scalar.Integration.Operations.ScheduledReferenceActivation
open private radialDyad_tendsto StageSchedule.dyadicDepth_eventually
  from QG.Scalar.Integration.Operations.DyadicClockMesh

/-- The continuation dates for depth `n`, measured from the original
launch dates and enlarged to account for the fourth neighboring dyad. -/
def regularHeatScheduledTubeSlab {J : ℝ} (a : QG.Canonical.BH.Pair J) (n : ℕ) (i : Bool) : Set ℝ :=
  let launch := (a.ref i).evolution.launch 8
  Icc launch (launch + 200 * max 100 (n + 1 : ℝ))

/-- Pay the squared reciprocal widths for both selected ratio charts in the
same physical stage row as the original reference energy. The chart
overlap holds on the entire selected slab at each depth. -/
theorem regularHeatScheduledTube_exists_paid_widths {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (base : Schedule) (A : ScheduleInputs) (k : ℕ) :
    ∃ (ε : ℕ → Bool → ℝ) (W : ℕ → ℝ) (hW : ∀ n, 0 ≤ W n)
      (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n)
      (S : StageSchedule ((A.withFixedCost W hW).withFixedCost B hB)) (p : ℕ → ℕ)
      (hStart : ∀ n, S.start n = r (p n)) (hGap : ∀ n, p n + 12 ≤ p (n + 1)),
      (∀ n i, 0 < ε n i ∧ ((ε n i)⁻¹) ^ (2 : ℕ) ≤ W n) ∧
      (∀ n i, ∀ (t : regularHeatScheduledTubeSlab a n i) {s : Schedule} {j : ℕ}
        (T : Stage s j), T.valid → ∀ {L : ℝ}, 0 < L → ∀ {I : Set (Coeff T)}, IsOpen I →
        (∀ q ∈ I, amplitude T q ∈ T.tube ∧
          xNorm 6 (dilatedEnergy L⁻¹ (toEnergy units (datum T q)) - (a.ref i).evolution.y t) < ε n i) →
        ∀ q ∈ I, ContDiffAt ℝ (k + 1 : ℕ) (ratio T) q) ∧
      let s := S.installedDyadicClockSchedule base (S.dyadicDepth_spacing p hStart hGap).1
      ∀ᶠ j in atTop,
        ReferenceActivationCost a s 10 j (r j ^ ScheduleInputs.exponent (s.m j)) ∧
        (∀ i, ((ε (s.m j) i)⁻¹) ^ (2 : ℕ) ≤ r j ^ ScheduleInputs.exponent (s.m j)) ∧
        ∀ R, active R j → ∀ i, ∀ t ∈ Icc 0 (2 * activation s R / R),
          (a.ref i).evolution.launch 8 + t ∈ regularHeatScheduledTubeSlab a (s.m j) i := by
  have hCompact (n : ℕ) (i : Bool) : IsCompact (regularHeatScheduledTubeSlab a n i) :=
    isCompact_Icc
  have hNonempty (n : ℕ) (i : Bool) : (regularHeatScheduledTubeSlab a n i).Nonempty := by
    refine ⟨(a.ref i).evolution.launch 8, le_rfl, le_add_of_nonneg_right ?_⟩
    positivity
  choose ε hε hOverlap using fun n i =>
    continuation_compact_ratio_overlap (a.ref i).evolution (hCompact n i) (hNonempty n i) k
  let W (n : ℕ) := max (((ε n false)⁻¹) ^ (2 : ℕ)) (((ε n true)⁻¹) ^ (2 : ℕ))
  have hW (n : ℕ) : 0 ≤ W n :=
    (sq_nonneg _).trans (le_max_left _ _)
  have hWidth (n : ℕ) (i : Bool) : ((ε n i)⁻¹) ^ (2 : ℕ) ≤ W n := by
    cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  obtain ⟨B, hB, S, p, hStart, hGap, hPaid⟩ :=
    exists_paidReferenceActivationSchedule a base (A.withFixedCost W hW)
  let steps := S.dyadicDepth_spacing p hStart hGap
  let s := S.installedDyadicClockSchedule base steps.1
  refine ⟨ε, W, hW, B, hB, S, p, hStart, hGap, fun n i => ⟨hε n i, hWidth n i⟩, ?_, ?_⟩
  · intro n i t σ j T hT L hL I hI hNear q hq
    simpa only [Nat.cast_succ] using hOverlap n i t T hT hL hI hNear q hq
  · change ∀ᶠ j in atTop, _
    filter_upwards [hPaid, StageSchedule.dyadicDepth_eventually S, radialDyad_tendsto.eventually S.indexEventually]
      with j hPay hDepth hStage
    have hm : s.m = S.dyadicDepth := rfl
    have hRow : W (s.m j) ≤ r j ^ ScheduleInputs.exponent (s.m j) := by
      have hCost : W (s.m j) ≤ ((A.withFixedCost W hW).withFixedCost B hB).cost (s.m j) (r j) :=
        (le_max_right _ _).trans ((le_abs_self _).trans (le_max_left _ _))
      apply hCost.trans ((le_abs_self _).trans ?_)
      rw [hm, hDepth]
      exact hStage.2.2.2.1 _ (Nat.le_succ _)
    refine ⟨hPay, fun i => (hWidth _ i).trans hRow, ?_⟩
    intro R hR i t ht
    have hHeight : s.h (j + 4) ≤ max 100 (s.m j + 1 : ℝ) := by
      apply max_le_max le_rfl
      exact_mod_cast (depth_four_le steps.1 steps.2 j)
    exact ⟨le_add_of_nonneg_right ht.1, add_le_add_right
      (ht.2.trans ((activation_relative_le_fourth s hR).trans
        (mul_le_mul_of_nonneg_left hHeight (by norm_num)))) _⟩

end QG.Scalar.Fields
