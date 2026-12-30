import QG.Scalar.Fields.Energy.Preparation.RegularActivationBandSchedule
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedActivationCollar

/-! The prepared energy aperture is paid on the same dyadic schedule as
the reference and probe costs. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Integration (ScheduleInputs StageSchedule)
open private depth_four_le from QG.Scalar.Integration.Operations.ScheduledReferenceActivation

/-- Both stationary continuation intervals are fixed by the clock depth. -/
def regularEnergyActivationDates {J : ℝ} (a : QG.Canonical.BH.Pair J) (n : ℕ) (i : Bool) : Set ℝ :=
  let l := (a.ref i).evolution.launch 8
  Icc l (l + 200 * max 100 (n + 1 : ℝ))

/-- Increase the existing fixed rows by the two compact reference caps
and their chosen order-six aperture. The same dyadic starts pay the
strict inverse-shear preparation inequality and the other regular costs.
The shear and the aperture may depend on depth and are fixed before the
starts. -/
theorem exists_paidRegularEnergyActivationSchedule {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (base : Schedule) (A : ScheduleInputs) {lo hi : ℕ → ℝ}
    (D : ∀ n, RegularEnergyAnnularCubic units (lo n) (hi n))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (W : ℕ → ℝ) (hW : ∀ n, 0 ≤ W n) :
    ∃ (V : ℕ → ℝ) (hV : ∀ n, 0 ≤ V n)
      (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n)
      (S : StageSchedule ((A.withFixedCost V hV).withFixedCost B hB)) (p : ℕ → ℕ)
      (hStart : ∀ n, S.start n = r (p n)) (hGap : ∀ n, p n + 12 ≤ p (n + 1)),
      let s := S.installedDyadicClockSchedule base (S.dyadicDepth_spacing p hStart hGap).1
      ∀ᶠ j in atTop,
        ReferenceActivationCost a s 10 j
          (min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j)) ∧
        W (s.m j) ≤ min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j) ∧
        ∀ R, active R j → ∀ i t, t ∈ Icc 0 (2 * activation s R / R) →
          let T := (a.ref i).evolution
          let τ := T.launch 8 + t
          let b := s.band j
          let E := (3 ^ (6 : ℕ) * (2 * Real.sqrt units.hbar) + regularEnergyNativeReferenceRate) /
            b + (2 * 4 ^ (6 : ℕ)) ^ 2 * R⁻¹
          let N := 2 * 4 ^ (6 : ℕ) * xNorm 6 (T.y τ)
          τ ∈ regularEnergyActivationDates a (s.m j) i ∧
            (2 * 4 ^ (6 : ℕ) + regularEnergyPreparedFixedAnnulusRate (D (s.m j)) 6 * (E + 2 * N)) * E +
              (2 * 4 ^ (6 : ℕ)) * ((2 / b) * (2 * 4 ^ (7 : ℕ) * xNorm 7 (T.y τ))) < ε (s.m j) := by
  have hCompact (n : ℕ) (i : Bool) : IsCompact (regularEnergyActivationDates a n i) :=
    isCompact_Icc
  choose X hX hCap using fun n i m =>
    continuation_compact_xNorm_bound (a.ref i).evolution (hCompact n i) m
  let M (n m : ℕ) := max (X n false m) (X n true m)
  have hM n m : 0 ≤ M n m := (hX n false m).trans (le_max_left _ _)
  have hUniform n i m (t : ℝ) (ht : t ∈ regularEnergyActivationDates a n i) :
      xNorm m ((a.ref i).evolution.y t) ≤ M n m := by
    exact (hCap n i m t ht).trans (by cases i <;> simp [M])
  choose Q hQ hBudget using fun n =>
    regularEnergyPrepared_activation_budget (D n) (hM n 6) (hM n 7) (hε n)
  let V n := max (W n) (Q n)
  have hV n : 0 ≤ V n := (hW n).trans (le_max_left _ _)
  obtain ⟨B, hB, S, p, hStart, hGap, hPaid⟩ := exists_paidRegularActivationSchedule a base A V hV
  let steps := S.dyadicDepth_spacing p hStart hGap
  let s := S.installedDyadicClockSchedule base steps.1
  refine ⟨V, hV, B, hB, S, p, hStart, hGap, ?_⟩
  have hSmall := (s.slow s.band (by simp)).2.1 (1 / 2) (by norm_num)
  filter_upwards [hPaid, hSmall, eventually_ge_atTop (4 : ℕ)] with j hj hBand hj₄
  refine ⟨hj.1, (le_max_left _ _).trans hj.2, ?_⟩
  intro R hR i t ht T τ b E N
  have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hr₁₆ : 16 ≤ r j := by
    simpa only [r, show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num] using
      (pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2) hj₄)
  have hb : 1 ≤ b := by
    show 1 ≤ s.band j
    linarith [s.aperture j, Real.log_nonneg hr]
  have hbR : b ≤ R := by
    have hBound : b ≤ Real.sqrt (r j) := by
      rw [abs_of_nonneg (show 0 ≤ s.band j from zero_le_one.trans hb)] at hBand
      simpa only [zero_add, Real.sqrt_eq_rpow] using hBand
    have hsqrt : Real.sqrt (r j) ≤ r j / 4 := by
      apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr₁₆) (show 0 ≤ r j from zero_le_one.trans hr)]
    exact hBound.trans (hsqrt.trans (by linarith [hR.2]))
  have hH : s.h (j + 4) ≤ max 100 (s.m j + 1 : ℝ) := by
    apply max_le_max le_rfl
    exact_mod_cast (depth_four_le steps.1 steps.2 j)
  have hDate : τ ∈ regularEnergyActivationDates a (s.m j) i := by
    have hElapsed := (activation_relative_le_fourth s hR).trans
      (mul_le_mul_of_nonneg_left hH (by norm_num : 0 ≤ (200 : ℝ)))
    exact ⟨le_add_of_nonneg_right ht.1, add_le_add_right (ht.2.trans hElapsed) _⟩
  have hQpaid : Q (s.m j) ≤ 2 * b := (le_max_right _ _).trans (hj.2.trans (min_le_right _ _))
  exact ⟨hDate, hBudget (s.m j) hQpaid hb hbR
    (hUniform _ i 6 τ hDate) (hUniform _ i 7 τ hDate)⟩

end QG.Scalar.Fields
