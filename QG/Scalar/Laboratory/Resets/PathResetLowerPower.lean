import QG.Scalar.Laboratory.Resets.CoordinateLowerSector

/-! Diagonal occupation bounds for the bounded lowering rows. -/

noncomputable section

open scoped BigOperators ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Spectral
open private occupationGrid lowerSector lowerSector_coeff from QG.Scalar.Laboratory.Resets.CoordinateLowerSector

set_option autoImplicit false

variable {n : ℕ}

private theorem occupation_norm_sq (u : (oscillatorSpace n).E) :
    (∑' a : Occupation n, ENNReal.ofReal (‖(occupationGrid n).repr u a‖ ^ 2)) =
      ENNReal.ofReal (‖u‖ ^ 2) := by
  have hTwo : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hSum : Summable (fun a => ‖(occupationGrid n).repr u a‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp ((occupationGrid n).repr u)).summable hTwo
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hSum]
  congr 1
  symm
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using
    lp.norm_rpow_eq_tsum hTwo ((occupationGrid n).repr u)

private theorem lowerSector_norm_sq (k : ℕ) (i : Fin n) (u : (oscillatorSpace n).E) :
    ENNReal.ofReal (‖lowerSector k i u‖ ^ 2) =
      ∑' a : Occupation n, if level a = k then
        ENNReal.ofReal ((a i : ℝ) + 1) *
          ENNReal.ofReal (‖(occupationGrid n).repr u (a + step i)‖ ^ 2) else 0 := by
  rw [← occupation_norm_sq (lowerSector k i u)]
  apply tsum_congr
  intro a
  simp only [HilbertBasis.repr_apply_apply, lowerSector_coeff]
  split
  · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity), ENNReal.ofReal_mul (by positivity)]
  · simp

/-- The squared row norms, summed over the original coordinates and all
output occupation levels, are bounded by the squared additive graph norm. -/
theorem lowerSector_weightedPower_le {d : ℕ} (W : Fin n → ℝ) (hw : ∀ i, 1 ≤ W i)
    {u y : (oscillatorSpace n).E}
    (hy : Graph (basisSpectrum (occupationGrid n)
      (fun a => (1 + ∑ i, W i * (a i : ℝ)) ^ (2 * d + 1))).operator u y) :
    (∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 2) ^ (2 * d)) *
      ∑ i, ENNReal.ofReal ((W i ^ d) ^ 2) * ENNReal.ofReal (‖lowerSector k i u‖ ^ 2)) ≤
      ENNReal.ofReal (‖y‖ ^ 2) := by
  classical
  let G (a : Occupation n) := 1 + ∑ i, W i * (a i : ℝ)
  let C (a : Occupation n) := ENNReal.ofReal (‖(occupationGrid n).repr u a‖ ^ 2)
  let Q (i : Fin n) (a : Occupation n) := ENNReal.ofReal ((G a ^ (2 * d)) ^ 2 * (a i : ℝ)) * C a
  have hw₀ (i : Fin n) : 0 ≤ W i := zero_le_one.trans (hw i)
  have hG (a : Occupation n) : 1 + (level a : ℝ) ≤ G a := by
    simp only [G, level, Nat.cast_sum, add_le_add_iff_left]
    exact Finset.sum_le_sum fun i _ => le_mul_of_one_le_left (Nat.cast_nonneg _) (hw i)
  have hG₁ (a : Occupation n) : 1 ≤ G a := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (hG a)
  have hG₀ (a : Occupation n) : 0 ≤ G a := zero_le_one.trans (hG₁ a)
  have hWeight (k : ℕ) (i : Fin n) (a : Occupation n) (ha : level a = k) :
      ((k : ℝ) + 2) ^ (2 * d) * (W i ^ d) ^ 2 ≤ (G (a + step i) ^ (2 * d)) ^ 2 := by
    have hLevel : (k : ℝ) + 2 ≤ G (a + step i) := by
      have h := hG (a + step i)
      rw [level_add_step, ha, Nat.cast_succ] at h
      linarith only [h]
    have hCoord : 1 ≤ ((a + step i) i : ℝ) := by
      simp only [Pi.add_apply, step_self, Nat.cast_add, Nat.cast_one]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hWeight : W i ≤ G (a + step i) := by
      calc
        _ ≤ W i * ((a + step i) i : ℝ) := le_mul_of_one_le_right (hw₀ i) hCoord
        _ ≤ ∑ j, W j * ((a + step i) j : ℝ) :=
          Finset.single_le_sum (fun j _ => mul_nonneg (hw₀ j) (Nat.cast_nonneg _)) (Finset.mem_univ i)
        _ ≤ _ := le_add_of_nonneg_left zero_le_one
    have hp : (W i ^ d) ^ 2 ≤ G (a + step i) ^ (2 * d) := by
      rw [← pow_mul, Nat.mul_comm d 2]
      exact pow_le_pow_left₀ (hw₀ i) hWeight _
    rw [pow_two (G (a + step i) ^ (2 * d))]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hLevel _) hp (sq_nonneg _)
      (pow_nonneg (hG₀ _) _)
  have hRow (k : ℕ) (i : Fin n) :
      ENNReal.ofReal (((k : ℝ) + 2) ^ (2 * d)) *
        (ENNReal.ofReal ((W i ^ d) ^ 2) * ENNReal.ofReal (‖lowerSector k i u‖ ^ 2)) ≤
      ∑' a, if level a = k + 1 then Q i a else 0 := by
    rw [lowerSector_norm_sq, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum ?_).trans
      (ENNReal.tsum_comp_le_tsum_of_injective (f := fun a : Occupation n => a + step i)
        (fun _ _ h => add_right_cancel h) (fun a => if level a = k + 1 then Q i a else 0))
    intro a
    by_cases ha : level a = k
    · have hNext : level (a + step i) = k + 1 := by rw [level_add_step, ha]
      have hCoord : ((a + step i) i : ℝ) = (a i : ℝ) + 1 := by
        simp only [Pi.add_apply, step_self, Nat.cast_add, Nat.cast_one]
      simp only [ha, hNext, ite_true, Q, C, hCoord, ← mul_assoc]
      apply mul_le_mul_left
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hWeight k i a ha) (by positivity))
    · simp [ha]
  have hTotal (a : Occupation n) :
      (∑ i, Q i a) ≤ ENNReal.ofReal ((G a ^ (2 * d + 1)) ^ 2) * C a := by
    simp only [Q, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _),
      ← Nat.cast_sum, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    rw [pow_succ (G a) (2 * d), mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    calc
      (level a : ℝ) ≤ G a := (le_add_of_nonneg_left zero_le_one).trans (hG a)
      _ ≤ (G a) ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_right (hG₀ a) (hG₁ a)
  calc
    _ ≤ ∑' k, ∑ i, ∑' a, if level a = k + 1 then Q i a else 0 := by
      apply ENNReal.tsum_le_tsum
      intro k
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hRow k i
    _ = ∑' k, ∑' a, ∑ i, if level a = k + 1 then Q i a else 0 := by
      apply tsum_congr
      intro k
      exact (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
    _ ≤ ∑' a, ∑ i, Q i a := by
      rw [ENNReal.tsum_comm]
      apply ENNReal.tsum_le_tsum
      intro a
      cases level a with
      | zero => simp
      | succ j =>
        rw [tsum_eq_single j]
        · simp
        · intro k hk
          simp [Ne.symm hk]
    _ ≤ ∑' a, ENNReal.ofReal ((G a ^ (2 * d + 1)) ^ 2) * C a := ENNReal.tsum_le_tsum hTotal
    _ = ENNReal.ofReal (‖y‖ ^ 2) := by
      rw [← occupation_norm_sq y]
      apply tsum_congr
      intro a
      have h := (basisOperator (occupationGrid n) _ _ _).mp hy a
      change (occupationGrid n).repr y a = (↑(G a ^ (2 * d + 1)) : ℂ) * (occupationGrid n).repr u a at h
      rw [h, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (hG₀ a) _),
        ENNReal.ofReal_mul (sq_nonneg _)]

end QG.Scalar.Laboratory
