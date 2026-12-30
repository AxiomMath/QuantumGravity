import QG.Scalar.Fields.Peierls.WaitAngularFourierJets

/-! Arbitrary Sobolev weights on the angular Fourier representatives. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry

/-- Ordered Euclidean L² derivatives of order at most `n` control the
radial frequency weight of order `n` in the same Fourier convention. -/
theorem angularFourierL2_norm_pow_memLp {f : Function3} {n : ℕ} (H : SpatialLpJets 2 n f) :
    MemLp (fun k => ‖k‖ ^ n • angularFourierL2 (H.value.toLp f) k) 2 volume := by
  induction n generalizing f with
  | zero =>
    simpa only [pow_zero, one_smul] using (Lp.memLp (angularFourierL2 (H.value.toLp f)))
  | succ n ih =>
    let P := angularFourierL2 (H.value.toLp f)
    let D (i : Axis) := angularFourierL2 ((H.diff i).value.toLp (partialD f i))
    have hD : MemLp (fun k => ∑ i : Axis, ‖‖k‖ ^ n • D i k‖) 2 volume :=
      memLp_finsetSum _ fun i _ => (ih (H.diff i)).norm
    apply hD.mono' ((continuous_norm.pow _).aestronglyMeasurable.smul (Lp.memLp P).aestronglyMeasurable)
    filter_upwards [ae_all_iff.mpr (fun i => angularFourierL2_partialD (H.lower (by omega : 1 ≤ n + 1)) i)]
      with k hk
    have hsum : ‖k‖ ≤ ∑ i : Axis, ‖k i‖ := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)
    change ‖‖k‖ ^ (n + 1) • P k‖ ≤ ∑ i : Axis, ‖‖k‖ ^ n • D i k‖
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg k) _), pow_succ, mul_assoc]
    calc
      ‖k‖ ^ n * (‖k‖ * ‖P k‖) ≤ ‖k‖ ^ n * ((∑ i : Axis, ‖k i‖) * ‖P k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum (norm_nonneg _)) (by positivity)
      _ = ∑ i : Axis, ‖‖k‖ ^ n • D i k‖ := by
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [show D i k = _ from hk i, norm_smul, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (norm_nonneg k) _)]

/-- The inhomogeneous Fourier weight follows from the unweighted and
radially weighted L² conditions. -/
theorem memLp_bracket_pow_smul {f : Space3 → ℂ} {n : ℕ} (h₀ : MemLp f 2 volume)
    (hn : MemLp (fun k => ‖k‖ ^ n • f k) 2 volume) :
    MemLp (fun k => bracket k ^ n • f k) 2 volume := by
  have hweight : Continuous (fun k : Space3 => bracket k ^ n) := by
    unfold bracket
    fun_prop
  apply ((h₀.norm.add hn.norm).const_mul ((2 : ℝ) ^ n)).mono'
    (hweight.aestronglyMeasurable.smul h₀.aestronglyMeasurable)
  filter_upwards with k
  have hb₀ : 0 ≤ bracket k := Real.sqrt_nonneg _
  have hb : bracket k ≤ 1 + ‖k‖ := by
    have hs : bracket k ^ 2 = 1 + ‖k‖ ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith [norm_nonneg k]
  change ‖bracket k ^ n • f k‖ ≤ 2 ^ n * (‖f k‖ + ‖‖k‖ ^ n • f k‖)
  simp only [norm_smul, Real.norm_of_nonneg (pow_nonneg hb₀ _),
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg k) _)]
  by_cases hk : ‖k‖ ≤ 1
  · have hB : bracket k ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ hb₀ (by linarith) n
    exact (mul_le_mul_of_nonneg_right hB (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
  · have hB : bracket k ^ n ≤ (2 * ‖k‖) ^ n := pow_le_pow_left₀ hb₀ (by linarith) n
    rw [mul_pow] at hB
    exact (mul_le_mul_of_nonneg_right hB (norm_nonneg _)).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity))

end QG.Scalar.Fields
