import QG.Scalar.Laboratory.Newton.Densities.NewtonNearPerturb

/-! Transfer of the centered near-row residual from a comparison vector to the load. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering

set_option autoImplicit false

/-- Sum the near-row residuals at the comparison vector and use the near-shell
operator bound to transfer the result at the same scalar to the load. -/
theorem newton_gram_transfer {H : Hilbert} {E : Spectrum H} {a ζ : ℝ} {C : ℕ → Op H}
    (D : TrialShellBounds E C a ζ) (hζ : ζ ≤ 1 / 200) {L t B d : ℝ}
    (hL : 0 < L) (ht : 0 < t) (htB : t ≤ B * L) (hdB : |d| ≤ B)
    (I : Finset ℕ) (hI : I.card ≤ 5) (hnear : ∀ i ∈ I, a * (2 : ℝ) ^ i ≤ 4 * t)
    (b : ℕ → ℝ) (hSum : d = t / L + ∑ j ∈ I, b j) {u v : H.E}
    (hUV : ‖v - u‖ ≤ 2 * L ^ (-(7 / 8) : ℝ))
    (hRow : ∀ i ∈ I, ‖C i u - (L * b i) • u‖ ≤ L ^ (1 / 8 : ℝ)) :
    ‖(∑ i ∈ I, C i v) - (L * d - t) • v‖ ≤ (5 + 6 * B) * L ^ (1 / 8 : ℝ) := by
  have hShift : L * d - t = ∑ j ∈ I, L * b j := by
    have hCancel : L * (t / L) = t := by field_simp
    rw [← Finset.mul_sum, hSum, mul_add, hCancel]
    ring
  have hComparison : ‖(∑ i ∈ I, C i u) - (L * d - t) • u‖ ≤ 5 * L ^ (1 / 8 : ℝ) := calc
    ‖(∑ i ∈ I, C i u) - (L * d - t) • u‖ = ‖∑ i ∈ I, (C i u - (L * b i) • u)‖ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hShift]
    _ ≤ ∑ i ∈ I, ‖C i u - (L * b i) • u‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ I, L ^ (1 / 8 : ℝ) := Finset.sum_le_sum hRow
    _ = (I.card : ℝ) * L ^ (1 / 8 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 5 * L ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hI)
      (Real.rpow_nonneg hL.le _)
  have hScaledD : |L * d| ≤ B * L := by
    rw [abs_mul, abs_of_pos hL, mul_comm B L]
    exact mul_le_mul_of_nonneg_left hdB hL.le
  have hCoeff : t + |L * d - t| ≤ 3 * B * L := by
    have hAbs : |L * d - t| ≤ |L * d| + t := by
      simpa only [Real.norm_eq_abs, abs_of_pos ht] using norm_sub_le (L * d) t
    linarith only [hAbs, hScaledD, htB]
  have hDist : ‖u - v‖ ≤ 2 * L ^ (-(7 / 8) : ℝ) := by
    rw [norm_sub_rev u v]
    exact hUV
  have hScale : L * L ^ (-(7 / 8) : ℝ) = L ^ (1 / 8 : ℝ) := calc
    _ = L ^ (1 : ℝ) * L ^ (-(7 / 8) : ℝ) := by rw [Real.rpow_one]
    _ = _ := by
      rw [← Real.rpow_add hL]
      norm_num
  calc
    ‖(∑ i ∈ I, C i v) - (L * d - t) • v‖ ≤
        ‖(∑ i ∈ I, C i u) - (L * d - t) • u‖ + (t + |L * d - t|) * ‖u - v‖ :=
      newton_near_perturb D hζ ht I hI hnear (L * d - t) u v
    _ ≤ 5 * L ^ (1 / 8 : ℝ) + (3 * B * L) * (2 * L ^ (-(7 / 8) : ℝ)) :=
      add_le_add hComparison (mul_le_mul hCoeff hDist (norm_nonneg _)
        ((add_nonneg ht.le (abs_nonneg _)).trans hCoeff))
    _ = 5 * L ^ (1 / 8 : ℝ) + (6 * B) * (L * L ^ (-(7 / 8) : ℝ)) := by ring
    _ = (5 + 6 * B) * L ^ (1 / 8 : ℝ) := by rw [hScale, add_mul]

end QG.Scalar.Laboratory
