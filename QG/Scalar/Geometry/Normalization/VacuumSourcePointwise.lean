import QG.Scalar.Geometry.Normalization.VacuumGradientBound
import QG.Scalar.Geometry.Normalization.VacuumStressSource

/-! Pointwise source bound with the quartic regularization scale. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry

private theorem fourth_root_pow_four {y : ℝ} (hy : 0 ≤ y) :
    (y ^ ((4 : ℝ)⁻¹)) ^ (4 : ℕ) = y := by
  rw [← Real.rpow_natCast, show (↑(4 : ℕ) : ℝ) = 4 by norm_num, ← Real.rpow_mul hy,
    inv_mul_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), Real.rpow_one]

/-- For the fourth-power regularization, the source denominator takes the
same form as on each rescaled fiber. -/
theorem regularized_vacuum_source_eq_sqrt {h : Function3} (hs : ContDiff ℝ 2 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {r : ℝ} (hr : 0 < r) (i : Axis) (x : Space3) :
    let u : Function3 := fun y => (h y + r^4) ^ ((4 : ℝ)⁻¹)
    partialD u i x * grad2 u x =
      r^4 * partialD h i x * grad2 h x / (16 * (√(h x + r^4))^5) := by
  let u : Function3 := fun y => (h y + r^4) ^ ((4 : ℝ)⁻¹)
  have hu : 0 ≤ u x := Real.rpow_nonneg (add_nonneg (hn x) (pow_nonneg hr.le 4)) _
  have hu4 : u x ^ 4 = h x + r^4 := fourth_root_pow_four (add_nonneg (hn x) (pow_nonneg hr.le 4))
  have hEq : √(h x + r^4) = u x ^ 2 := by
    rw [← hu4, show u x ^ 4 = (u x ^ 2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]
  change partialD u i x * grad2 u x = _
  rw [regularized_vacuum_source_eq hs hn he (pow_pos hr 4) i x, hEq]
  ring

/-- The root-gradient bound pays for three factors of the source.
The remaining inverse factor is the one controlled by the quartic
sublevel estimate. -/
theorem norm_regularized_vacuum_source_le_inverse {h : Function3} (hs : ContDiff ℝ 4 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (x : Space3)
    (hG : ∀ j, ‖vacuumRootGradient h j x‖ ≤ M) (i : Axis) :
    let u : Function3 := fun y => (h y + r^4) ^ ((4 : ℝ)⁻¹)
    ‖partialD u i x * grad2 u x‖ ≤ (9 * M^3) * (r^3 / (h x + r^4)) := by
  let u : Function3 := fun y => (h y + r^4) ^ ((4 : ℝ)⁻¹)
  have hu : 0 < u x := Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (hn x) (pow_pos hr 4)) _
  have hu4 : u x ^ 4 = h x + r^4 := fourth_root_pow_four (add_nonneg (hn x) (pow_nonneg hr.le 4))
  have hru : r ≤ u x := by
    have hPow : r^4 ≤ u x^4 := hu4 ▸ le_add_of_nonneg_left (hn x)
    by_contra! hlt
    exact ((pow_lt_pow_left₀ hlt hu.le (by decide : 4 ≠ 0)).not_ge hPow)
  have hSu : √(h x) ≤ u x^2 := by
    have heq : √(h x + r^4) = u x ^ 2 := by
      rw [← hu4, show u x ^ 4 = (u x ^ 2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]
    exact heq ▸ Real.sqrt_le_sqrt (le_add_of_nonneg_right (pow_nonneg hr.le 4))
  have hQ := vacuum_quotient_eq_root_gradient_sq hn he x
  have hSum : (∑ j, (vacuumRootGradient h j x)^2) ≤ 3 * M^2 := by
    refine (Finset.sum_le_sum (g := fun _ : Axis => M^2) fun j _ => ?_).trans_eq ?_
    · have hb := pow_le_pow_left₀ (norm_nonneg _) (hG j) 2
      simpa only [Real.norm_eq_abs, sq_abs] using hb
    · norm_num [Finset.sum_const]
  have hΔh : grad2 h x ≤ (36 * M^2) * u x^2 := by
    by_cases hz : h x = 0
    · have hzero : grad2 h x = 0 := by
        simp only [grad2, partialD₂_eq_zero_of_vacuum_polynomial_zero hs hn he hz, Finset.sum_const_zero]
      rw [hzero]
      positivity
    · have hx : 0 < h x := lt_of_le_of_ne (hn x) (Ne.symm hz)
      have hEq := (div_eq_iff (Real.sqrt_pos_of_pos hx).ne').1 hQ
      rw [hEq]
      calc
        12 * (∑ j, (vacuumRootGradient h j x)^2) * √(h x) ≤
            12 * (3 * M^2) * u x^2 := by gcongr
        _ = _ := by ring
  have hΔ := (fourth_root_regularized_laplacian (hs.of_le (by decide)) hn he (pow_pos hr 4)).2 x
  have hd := (norm_regularized_root_partialD_le (hs.of_le (by decide)) hn (pow_pos hr 4) i x).trans (hG i)
  change ‖partialD u i x‖ ≤ M at hd
  change ‖partialD u i x * grad2 u x‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg hΔ.2]
  calc
    ‖partialD u i x‖ * grad2 u x ≤ M * grad2 u x :=
      mul_le_mul_of_nonneg_right hd hΔ.2
    _ ≤ M * (r^4 * ((36 * M^2) * u x^2) / (4 * u x^7)) := by
      rw [hΔ.1]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hΔh (pow_nonneg hr.le 4)) (by positivity)) hM
    _ = (9 * M^3) * (r^3 / (u x^4)) * (r / u x) := by field_simp [hu.ne']; ring
    _ ≤ _ := by
      rw [hu4]
      exact mul_le_of_le_one_right (mul_nonneg (by positivity)
        (div_nonneg (pow_nonneg hr.le 3) (add_nonneg (hn x) (pow_nonneg hr.le 4))))
        ((div_le_one hu).2 hru)

end QG.Scalar.Geometry
