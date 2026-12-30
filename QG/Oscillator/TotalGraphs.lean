import QG.Oscillator.MatrixLaw
import QG.Spectral.TotalWeight

noncomputable section

namespace QG.Oscillator

open ScalarModel Spectral

variable {H : Hilbert} {n w : ℕ} {i j : Occupation n}

private theorem shiftLevel_sub_bound (hs : Shift w i j) :
    |shiftLevel i - shiftLevel j| ≤ (w : ℝ) := by
  apply abs_le.mpr
  have hi := hs.shiftLevel_le
  have hj := hs.symm.shiftLevel_le
  exact ⟨by linarith only [hj], by linarith only [hi]⟩

/-- On each prescribed interval of orders the section controls the total occupation scale uniformly. -/
theorem section_total_weight_estimate (n r w h k : ℕ) {c B a G L : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) (ha : 0 ≤ a) (hG : 0 ≤ G) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : Occupation n → ℝ) (T V : Entries n),
      WeightControl r a L G d → SectionControl r w h c B L T V d →
      ∀ (b : HilbertBasis (Occupation n) ℂ H.E) (A : Spectrum H), MatrixLaw b T A →
        ∀ p : ℝ, 0 ≤ p → p ≤ k →
          PowerEstimate A (weightSpectrum b shiftLevel) p p C := by
  let N : ℕ := (2 * w + 1) ^ n
  obtain ⟨R, hR⟩ := totalWeightEstimate (J := (w : ℝ)) (C := B + 3) N k hc
    (by positivity) (Nat.cast_nonneg _)
  let M := G * Real.exp (a * Real.sqrt R)
  let C := max 1 (lowerPowerConstant N c (B + 3) (Real.exp (2 * w * L)) M k)
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro d T V hd hsec b A hA p hp hpk
  obtain ⟨S,hS,rfl⟩ := hA.lifted
  have hlow (j : Occupation n) (hj : shiftLevel j < R) : d j ≤ M :=
    (hd.upper j).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hj.le) ha)) hG)
  have hshift := translateEntries_shift 1 hsec.shift
  exact hR hsec.coercive hS hA.form.nonnegative shiftLevel_one hd.lower shiftLevel_cofinite
    (fun i j hij => shiftLevel_sub_bound (hshift i j hij)) hlow p hp hpk

/-- A uniform polynomial entry bound gives a reverse comparison from the total occupation scale. -/
theorem section_polynomial_estimate (n r w h k m : ℕ) {c B L D : ℝ}
    (hB : 0 ≤ B) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : Occupation n → ℝ), (∀ j, d j ≤ D * shiftLevel j ^ m) →
      ∀ (T V : Entries n), SectionControl r w h c B L T V d →
      ∀ (b : HilbertBasis (Occupation n) ℂ H.E) (A : Spectrum H), MatrixLaw b T A →
        PowerEstimate (weightSpectrum b shiftLevel) A ((m : ℝ) * k) k C := by
  let N : ℕ := (2 * w + 1) ^ n
  let A := (B + 3) * D
  let K := upperPowerConstant N A (1 + (w : ℝ)) m k
  have hB' : 0 ≤ B + 3 := by positivity
  have hA : 0 ≤ A := mul_nonneg hB' hD.le
  refine ⟨max 1 K, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro d hd T V hsec b F hF x y hy
  obtain ⟨S,hS,rfl⟩ := hF.lifted
  have hshift := translateEntries_shift 1 hsec.shift
  have he (i j : Occupation n) : ‖translateEntries T 1 i j‖ ≤ A * shiftLevel j ^ (m : ℝ) := by
    dsimp only [A]
    rw [Real.rpow_natCast, mul_assoc]
    exact (hsec.coercive.entry i j).trans (mul_le_mul_of_nonneg_left (hd j) hB')
  obtain ⟨z, hz, hb⟩ := (sparse_of_shift hshift).polynomial hS.columns hF.form.nonnegative shiftLevel_one
    hA (Nat.cast_nonneg w) (Nat.cast_nonneg m) he
    (fun i j hij => shiftLevel_sub_bound (hshift i j hij)) k x y hy
  exact ⟨z, hz, hb.trans (mul_le_mul_of_nonneg_right (le_max_right 1 K) (norm_nonneg _))⟩

end QG.Oscillator
