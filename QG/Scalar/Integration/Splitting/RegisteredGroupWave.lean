import QG.Recognition.Fourier
import QG.Spectral.Continuous

/-! Spectral phases restricted to a bounded energy window are norm continuous. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredSplitting

open scoped NNReal
open ScalarModel Recognition
open private boundedSub bbSub from QG.Spectral.Continuous

set_option autoImplicit false

/-- A bounded spectral window gives an operator-norm Lipschitz phase with norm at most one. -/
theorem groupWave_continuous {H : Hilbert} (E : Spectrum H) {I : Set ℝ}
    (hI : MeasurableSet I) {M : ℝ} (hM : ∀ e ∈ I, |e| ≤ M) :
    Continuous (fun t : ℝ => E.bounded (wave t) * E.P I) ∧
      ∀ t : ℝ, ‖E.bounded (wave t) * E.P I‖ ≤ 1 := by
  let f (t : ℝ) := wave t * ind I
  have hf (t : ℝ) : IsBoundedBorel (f t) := bbMul (waveBB t) (indBB hI)
  have hCut (t : ℝ) : E.bounded (wave t) * E.P I = E.bounded (f t) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [mul_apply_eq_comp, ← boundedInd E hI]
    exact boundedMul E (waveBB t) (indBB hI) v
  let K : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  constructor
  · apply LipschitzWith.continuous (K := K)
    apply LipschitzWith.of_dist_le_mul
    intro t s
    rw [dist_eq_norm, Real.dist_eq, hCut t, hCut s]
    have hSub : E.bounded (f t - f s) = E.bounded (f t) - E.bounded (f s) :=
      ContinuousLinearMap.ext fun v => boundedSub E (hf t) (hf s) v
    rw [← hSub]
    refine boundedNorm E (bbSub (hf t) (hf s)) (mul_nonneg K.coe_nonneg (abs_nonneg _)) fun e => ?_
    change ‖wave t e * ind I e - wave s e * ind I e‖ ≤ max M 0 * |t - s|
    by_cases he : e ∈ I
    · simp only [ind, Set.indicator_of_mem he, Pi.one_apply, mul_one]
      have hPhase : wave t e = wave (t - s) e * wave s e := by
        have h := congrFun (waveAdd (t - s) s) e
        rwa [sub_add_cancel] at h
      have hDiff : wave t e - wave s e = (wave (t - s) e - 1) * wave s e := by
        rw [sub_mul, one_mul, ← hPhase]
      rw [hDiff, norm_mul, waveNorm, mul_one]
      calc
        _ ≤ |(t - s) * e| := by
          rw [wave, ← Real.norm_eq_abs]
          exact Real.norm_exp_I_mul_ofReal_sub_one_le
        _ ≤ max M 0 * |t - s| := by
          rw [abs_mul, mul_comm |t - s|]
          exact mul_le_mul_of_nonneg_right ((hM e he).trans (le_max_left _ _)) (abs_nonneg _)
    · simp only [ind, Set.indicator_of_notMem he, mul_zero, sub_self, norm_zero]
      exact mul_nonneg (le_max_right _ _) (abs_nonneg _)
  · intro t
    rw [hCut t]
    refine boundedNorm E (hf t) zero_le_one fun e => ?_
    by_cases he : e ∈ I <;> simp [f, ind, he, waveNorm]

end QG.Scalar.Integration.RegisteredSplitting
