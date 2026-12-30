import QG.Scalar.Geometry.Normalization.CalibrationLinearRemovalExact
import QG.Scalar.Geometry.Normalization.Vacuum

/-! The exact removal weight on the normalized physical time gradient. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Removal
open QG.Scalar.Geometry (weighted_amplitude_of_X)

private theorem gradient_bracket_bounds (k : Space3) :
    1 ≤ bracket k ∧ ‖k‖ ≤ bracket k ∧ Real.sqrt ‖k‖ ≤ bracket k := by
  unfold bracket
  refine ⟨Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _)), ?_, ?_⟩
  · exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  · apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (‖k‖-1), norm_nonneg k]

private theorem gradient_removal_sqrt_le (k : Space3) :
    removalWeight k * Real.sqrt ‖k‖ ≤ 1 + Real.sqrt ‖k‖ := by
  rw [removalWeight, show (-1 / 2 : ℝ) = -(1/2) by ring, Real.rpow_neg (norm_nonneg _),
    ← Real.sqrt_eq_rpow]
  by_cases hk : Real.sqrt ‖k‖ = 0
  · simp [hk]
  · rw [add_mul, one_mul, inv_mul_cancel₀ hk, add_comm]

/-- The square-root energy factor cancels the inverse square-root removal
cost. The remaining weight is bounded by the indicated Fourier norm, including
at zero momentum. -/
theorem normalized_time_gradient_removal (c : Constants) (m : ℕ) (b : ℝ) {grad : Amp}
    (hGrad : X (m+2) ((b ^ 2)⁻¹ • grad)) :
    let label := (b ^ 2)⁻¹ • toEnergy c grad
    Amplitude label ∧
      Amplitude (weightAmp (linearRemovalWeight (m+1)) label) ∧
      normAmp (weightAmp (linearRemovalWeight (m+1)) label) ≤
        (Real.sqrt c.hbar * (2 : ℝ)^(m+2)) * xNorm (m+2) ((b ^ 2)⁻¹ • grad) := by
  let u := (b ^ 2)⁻¹ • grad
  let s (k : Space3) := Real.sqrt (c.hbar * ‖k‖)
  let w (k : Space3) := linearRemovalWeight (m+1) k * s k
  let K := Real.sqrt c.hbar * (2 : ℝ)^(m+2)
  have hs : Measurable s := by dsimp [s]; fun_prop
  have hw : Measurable w := by
    exact (((measurable_const.add measurable_norm).pow_const (m+1)).mul
      measurable_removalWeight).mul hs
  have hu : (b ^ 2)⁻¹ • toEnergy c grad = weightedAmp u s := by
    funext k
    change (b ^ 2)⁻¹ • (s k • grad k) = s k • ((b ^ 2)⁻¹ • grad k)
    exact smul_comm _ _ _
  have hWeighted : weightAmp (linearRemovalWeight (m+1)) (weightedAmp u s) =
      weightedAmp u w := by
    funext k
    change linearRemovalWeight (m+1) k • (s k • u k) =
      (linearRemovalWeight (m+1) k * s k) • u k
    exact smul_smul _ _ _
  dsimp only
  rw [hu,hWeighted]
  refine ⟨(weighted_amplitude_of_X hGrad hs (B := Real.sqrt c.hbar) fun k => ?_).1,
    weighted_amplitude_of_X hGrad hw (B := K) fun k => ?_⟩
  · obtain ⟨hOne,_,hRoot⟩ := gradient_bracket_bounds k
    have hPow : bracket k ≤ bracket k^(m+2) := by
      nth_rw 1 [← pow_one (bracket k)]
      exact pow_le_pow_right₀ hOne (by omega)
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul c.quantum.le]
    exact mul_le_mul_of_nonneg_left (hRoot.trans hPow) (Real.sqrt_nonneg _)
  · obtain ⟨hOne,hNorm,hRoot⟩ := gradient_bracket_bounds k
    have hBr := zero_le_one.trans hOne
    have hPow : (1+‖k‖)^(m+1) ≤ (2*bracket k)^(m+1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hIR := gradient_removal_sqrt_le k
    have hWeight : 0 ≤ w k :=
      mul_nonneg (mul_nonneg (by positivity) (removalWeight_nonneg _)) (Real.sqrt_nonneg _)
    rw [abs_of_nonneg hWeight]
    calc
      w k = Real.sqrt c.hbar * ((1+‖k‖)^(m+1) * (removalWeight k * Real.sqrt ‖k‖)) := by
        dsimp only [w,linearRemovalWeight,s]
        rw [Real.sqrt_mul c.quantum.le]
        ring
      _ ≤ Real.sqrt c.hbar * ((2*bracket k)^(m+1) * (2*bracket k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hPow (hIR.trans (by linarith))
          (mul_nonneg (removalWeight_nonneg _) (Real.sqrt_nonneg _)) (by positivity))
          (Real.sqrt_nonneg _)
      _ = _ := by rw [← pow_succ, mul_pow]; dsimp [K]; ring

end QG.Scalar.Dynamics.Radiation
