import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
import QG.Scalar.Geometry.Flow.AmplitudeCore

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false

open private weighted_amp_of_bound normAmp_weighted_le normAmp_add_le
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

theorem flight_frame_first (c : Constants) {b R M : ℝ} (hb : 0 < b) (hR : 1 ≤ R) (hM : 1 ≤ M) :
    ∃ C ≥ (1:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ {f : Amp}, AmpCore c f → normAmp (toAmp c f) ≤ R →
      xNorm 1 f ≤ M*l^3 →
      let g := weightedAmp (toAmp c f) (fun k => 1+b*‖k‖)
      Amplitude g ∧ normAmp g ≤ C*l^2 := by

  let A : ℝ := 1 + b
  let B : ℝ := A * (Real.sqrt c.hbar)⁻¹
  let C : ℝ := 1 + (A * R + B * M)
  have hA : 0 ≤ A := add_nonneg zero_le_one hb.le
  have hB : 0 ≤ B := mul_nonneg hA (inv_nonneg.mpr (Real.sqrt_nonneg _))
  refine ⟨C, le_add_of_nonneg_right
    (add_nonneg (mul_nonneg hA (zero_le_one.trans hR)) (mul_nonneg hB (zero_le_one.trans hM))), ?_⟩
  intro l hl f hf hfNorm hxNorm g
  have hlPos : 0 < l := zero_lt_one.trans_le hl
  have hlSq : 1 ≤ l ^ 2 := one_le_pow₀ hl
  let w (k : Space3) : ℝ := 1 + b * ‖k‖
  let s (k : Space3) : ℝ := (Real.sqrt (c.hbar * ‖k‖))⁻¹
  let u (k : Space3) : ℝ := if ‖k‖ ≤ l ^ 2 then w k else 0
  let v (k : Space3) : ℝ := if ‖k‖ ≤ l ^ 2 then 0 else (w k / bracket k) * s k
  have hw (k : Space3) : 0 ≤ w k := add_nonneg zero_le_one (mul_nonneg hb.le (norm_nonneg _))
  have hs (k : Space3) : 0 ≤ s k := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hBracketOne (k : Space3) : 1 ≤ bracket k :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hBracketPos (k : Space3) : 0 < bracket k := zero_lt_one.trans_le (hBracketOne k)
  have hBracketNorm (k : Space3) : ‖k‖ ≤ bracket k :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have hCut : MeasurableSet {k : Space3 | ‖k‖ ≤ l ^ 2} :=
    measurableSet_le measurable_norm measurable_const
  have hwMeas : Measurable w := by dsimp [w]; fun_prop
  have hsMeas : Measurable s := by dsimp [s]; fun_prop
  have hBracketMeas : Measurable bracket := by unfold bracket; fun_prop
  have hu : Measurable u := Measurable.ite hCut hwMeas measurable_const
  have hv : Measurable v := Measurable.ite hCut measurable_const
    ((hwMeas.div hBracketMeas).mul hsMeas)
  have hu₀ : 0 ≤ A * l ^ 2 := mul_nonneg hA (sq_nonneg _)
  have hv₀ : 0 ≤ B / l := div_nonneg hB hlPos.le
  have huBound (k : Space3) : |u k| ≤ A * l ^ 2 := by
    by_cases hk : ‖k‖ ≤ l ^ 2
    · rw [show u k = w k from ite_eq_left hk, abs_of_nonneg (hw k)]
      dsimp only [A, w]
      rw [add_mul, one_mul]
      exact add_le_add hlSq (mul_le_mul_of_nonneg_left hk hb.le)
    · simpa only [u, ite_eq_right hk, abs_zero] using hu₀
  have hvBound (k : Space3) : |v k| ≤ B / l := by
    by_cases hk : ‖k‖ ≤ l ^ 2
    · simpa only [v, ite_eq_left hk, abs_zero] using hv₀
    · rw [show v k = (w k / bracket k) * s k from ite_eq_right hk,
        abs_of_nonneg (mul_nonneg (div_nonneg (hw k) (hBracketPos k).le) (hs k))]
      have hRatio : w k / bracket k ≤ A := by
        apply (div_le_iff₀ (hBracketPos k)).2
        dsimp only [w, A]
        rw [add_mul, one_mul]
        exact add_le_add (hBracketOne k) (mul_le_mul_of_nonneg_left (hBracketNorm k) hb.le)
      have hRoot : Real.sqrt c.hbar * l ≤ Real.sqrt (c.hbar * ‖k‖) := by
        calc
          _ = Real.sqrt (c.hbar * l ^ 2) := by rw [Real.sqrt_mul c.quantum.le, Real.sqrt_sq hlPos.le]
          _ ≤ _ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_of_not_ge hk) c.quantum.le)
      have hInv : s k ≤ (Real.sqrt c.hbar)⁻¹ / l := by
        simpa only [s, div_eq_mul_inv, mul_inv] using
          inv_anti₀ (mul_pos (Real.sqrt_pos.mpr c.quantum) hlPos) hRoot
      calc
        _ ≤ A * ((Real.sqrt c.hbar)⁻¹ / l) := mul_le_mul hRatio hInv (hs k) hA
        _ = B / l := (mul_div_assoc A (Real.sqrt c.hbar)⁻¹ l).symm
  have hSplit : g = weightedAmp (toAmp c f) u + weightedAmp (xWeight 1 f) v := by
    funext k
    change w k • (s k • f k) = u k • (s k • f k) + v k • (bracket k ^ (1 : ℕ) • f k)
    by_cases hk : ‖k‖ ≤ l ^ 2
    · simp [u, v, hk]
    · simp only [u, v, ite_eq_right hk, zero_mul, zero_smul, zero_add, pow_one, smul_smul]
      rw [mul_right_comm (w k / bracket k), div_mul_cancel₀ _ (hBracketPos k).ne']
  have huValid := weighted_amp_of_bound hf.2 hu hu₀ huBound
  have hvValid := weighted_amp_of_bound (hf.1 1) hv hv₀ hvBound
  rw [hSplit]
  refine ⟨amplitude_add huValid hvValid, (normAmp_add_le huValid hvValid).trans ?_⟩
  calc
    _ ≤ (A * l ^ 2) * normAmp (toAmp c f) + (B / l) * xNorm 1 f :=
      add_le_add (normAmp_weighted_le hf.2 hu hu₀ huBound)
        (normAmp_weighted_le (hf.1 1) hv hv₀ hvBound)
    _ ≤ (A * l ^ 2) * R + (B / l) * (M * l ^ 3) :=
      add_le_add (mul_le_mul_of_nonneg_left hfNorm hu₀) (mul_le_mul_of_nonneg_left hxNorm hv₀)
    _ = (A * R + B * M) * l ^ 2 := by field_simp [hlPos.ne']
    _ ≤ C * l ^ 2 :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)

end QG.Scalar.Fields
