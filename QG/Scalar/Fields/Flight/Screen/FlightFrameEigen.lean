import QG.Scalar.Fields.Flight.Screen.FlightFrameExponential
import QG.Scalar.Geometry.Normalization.EpochProjection
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The operator exponential preserves approximate real eigenvectors. -/

noncomputable section

namespace QG.Scalar.Fields

open QG.Scalar.Geometry (amplitudeSpace)

set_option autoImplicit false
set_option maxHeartbeats 700000

attribute [local instance] flightFrameTopology

theorem flight_frame_eigen {M : ℝ} (hM : 1 ≤ M) :
    ∃ C ≥ (1:ℝ), ∀ (B : amplitudeSpace →L[ℝ] amplitudeSpace) (r : ℝ),
      ‖B‖ ≤ M → |r| ≤ M → ∀ (u : amplitudeSpace),
      ‖NormedSpace.exp B u - Real.exp r • u‖ ≤ C * ‖B u - r • u‖ := by

  refine ⟨Real.exp M, Real.one_le_exp (zero_le_one.trans hM), ?_⟩
  intro B r hB hr u
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  let e := B u - r • u
  let F (n : ℕ) := (B ^ n) u - r ^ n • u
  have hFZero : F 0 = 0 := by simp [F]
  have hFOne : F 1 = e := by simp [F, e]
  have hStep (n : ℕ) : F (n + 1) = B (F n) + r ^ n • e := by
    simp only [F, e, pow_succ' B n, mul_apply_eq_comp, map_sub, map_smul,
      pow_succ r n, mul_smul, smul_sub]
    abel
  have hApply (v : amplitudeSpace) : ‖B v‖ ≤ M * ‖v‖ :=
    (B.le_opNorm v).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  have hScalar (n : ℕ) : ‖r ^ n • e‖ ≤ M ^ n * ‖e‖ := by
    rw [norm_smul, norm_pow, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg r) hr n) (norm_nonneg _)
  have hPower (n : ℕ) : ‖F (n + 1)‖ ≤ ((n + 1 : ℕ) : ℝ) * M ^ n * ‖e‖ := by
    induction n with
    | zero => simp [hFOne]
    | succ n ih =>
      rw [hStep]
      calc
        _ ≤ ‖B (F (n + 1))‖ + ‖r ^ (n + 1) • e‖ := norm_add_le _ _
        _ ≤ M * (((n + 1 : ℕ) : ℝ) * M ^ n * ‖e‖) + M ^ (n + 1) * ‖e‖ :=
          add_le_add ((hApply _).trans (mul_le_mul_of_nonneg_left ih hM₀)) (hScalar _)
        _ = _ := by simp only [Nat.cast_succ, pow_succ M n]; ring
  let a (n : ℕ) := (n.factorial : ℝ)⁻¹
  have hReal (x : ℝ) : HasSum (fun n => a n * x ^ n) (Real.exp x) := by
    simpa only [a, smul_eq_mul, Real.exp_eq_exp_ℝ] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  have hOperator : HasSum (fun n => a n • B ^ n) (NormedSpace.exp B) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B
  have hEval : HasSum (fun n => a n • (B ^ n) u) (NormedSpace.exp B u) := by
    simpa only [ContinuousLinearMap.apply_apply, smul_apply] using
      (ContinuousLinearMap.apply ℝ amplitudeSpace u).hasSum hOperator
  let d (n : ℕ) := a n • F n
  have hDiff : HasSum d (NormedSpace.exp B u - Real.exp r • u) := by
    simpa only [d, F, smul_sub, mul_smul] using hEval.sub ((hReal r).smul_const u)
  have hShift : HasSum (fun n => d (n + 1)) (NormedSpace.exp B u - Real.exp r • u) := by
    simpa only [Finset.sum_range_one, d, hFZero, smul_zero, sub_zero] using
      (hasSum_nat_add_iff' (f := d) 1).mpr hDiff
  have hMajor : HasSum (fun n => a n * M ^ n * ‖e‖) (Real.exp M * ‖e‖) :=
    (hReal M).mul_right _
  refine hShift.norm_le_of_bounded hMajor fun n => ?_
  have ha (j : ℕ) : 0 ≤ a j := by dsimp [a]; positivity
  have hCancel : a (n + 1) * ((n + 1 : ℕ) : ℝ) = a n := by
    dsimp only [a]
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hFac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hFac]
  calc
    ‖d (n + 1)‖ = a (n + 1) * ‖F (n + 1)‖ := by
      change ‖a (n + 1) • F (n + 1)‖ = _
      rw [norm_smul, Real.norm_of_nonneg (ha _)]
    _ ≤ a (n + 1) * (((n + 1 : ℕ) : ℝ) * M ^ n * ‖e‖) :=
      mul_le_mul_of_nonneg_left (hPower n) (ha _)
    _ = a n * M ^ n * ‖e‖ := by rw [← mul_assoc, ← mul_assoc, hCancel]

end QG.Scalar.Fields
