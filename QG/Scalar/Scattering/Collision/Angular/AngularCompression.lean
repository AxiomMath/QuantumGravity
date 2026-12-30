import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NoncommRing

/-! Quadratic compression and its cubic remainder for bounded generators.

Application to the unbounded signed Fock lift requires control of the
off-diagonal column and the exponential remainder on the packet tests, uniformly
as the packets narrow. The measured screened kernel and its deflection
comparison also require passage to that limit for the full spectral exponential.
-/

noncomputable section
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

private theorem exp_sub_quadratic_norm_le {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (X : B) :
    ‖NormedSpace.exp X - (1 + X + (1 / 2 : ℂ) • X ^ 2)‖ ≤
      ‖X‖ ^ 3 * Real.exp ‖X‖ / 6 := by
  let f (n : ℕ) : B := ((n.factorial : ℂ)⁻¹) • X ^ n
  have hf : HasSum f (NormedSpace.exp X) := NormedSpace.exp_series_hasSum_exp' X
  have hstart : (∑ n ∈ Finset.range 3, f n) = 1 + X + (1 / 2 : ℂ) • X ^ 2 := by
    simp [Finset.sum_range_succ, f, Nat.factorial, one_div]
  have hsplit := hf.summable.sum_add_tsum_nat_add 3
  rw [hstart, hf.tsum_eq] at hsplit
  rw [← hsplit, add_sub_cancel_left]
  let g (n : ℕ) : ℝ := (‖X‖ ^ 3 / 6) * (‖X‖ ^ n / n.factorial)
  have hg : HasSum g (‖X‖ ^ 3 / 6 * Real.exp ‖X‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ‖X‖).mul_left _
  have hterm (n : ℕ) : ‖f (n + 3)‖ ≤ g n := by
    have hfac : (n.factorial : ℝ) * 6 ≤ ((n + 3).factorial : ℝ) := by
      exact_mod_cast (show n.factorial * 6 ≤ (n + 3).factorial from
        Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add n 3))
    dsimp only [f]
    rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    calc
      _ ≤ ‖X‖ ^ (n + 3) / ((n + 3).factorial : ℝ) :=
        div_le_div_of_nonneg_right (norm_pow_le' X (by positivity)) (by positivity)
      _ ≤ ‖X‖ ^ (n + 3) / ((n.factorial : ℝ) * 6) :=
        div_le_div₀ (by positivity) le_rfl (by positivity) hfac
      _ = g n := by dsimp only [g]; rw [pow_add]; ring
  have hnorm : Summable (fun n => ‖f (n + 3)‖) := hg.summable.of_norm_bounded fun n => by
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hterm n
  exact ((norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hterm hg.summable)).trans_eq
    (hg.tsum_eq.trans (by ring))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The quadratic compression loss is the adjoint square of the off-diagonal
column into the complementary subspace. -/
theorem quadratic_compression_loss (A P : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hP : IsStarProjection P) :
    P * A ^ 2 * P - (P * A * P) ^ 2 = ((1 - P) * A * P).adjoint * ((1 - P) * A * P) := by
  let Q := 1 - P
  have hQ : IsStarProjection Q := hP.one_sub
  change _ = (Q * A * P).adjoint * (Q * A * P)
  rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, star_mul,
    hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq, hA.star_eq]
  have hp2 : (P * A * P) ^ 2 = P * A * P * A * P := calc
    _ = P * A * (P * P) * A * P := by noncomm_ring
    _ = _ := by rw [hP.isIdempotentElem.eq]
  calc
    _ = P * A * Q * A * P := by
      simp only [Q, hp2, mul_sub, mul_one, sub_mul]
      noncomm_ring
    _ = P * A * (Q * Q) * A * P := by rw [hQ.isIdempotentElem.eq]
    _ = _ := by noncomm_ring

/-- Compressing the bounded exponential differs from exponentiating its
compression by the negative quadratic loss, with an explicit cubic bound for
every real time in operator norm. -/
theorem norm_exponential_compression_residual_le (A P : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) (hP : IsStarProjection P) (s : ℝ) :
    ‖P * (NormedSpace.exp (((s : ℂ) * Complex.I) • A) - 1) * P -
      (NormedSpace.exp (((s : ℂ) * Complex.I) • (P * A * P)) - 1) +
      ((s : ℂ) ^ 2 / 2) • (((1 - P) * A * P).adjoint * ((1 - P) * A * P))‖ ≤
        (|s| * ‖A‖) ^ 3 * Real.exp (|s| * ‖A‖) / 3 := by
  let z := (s : ℂ) * Complex.I
  let B := P * A * P
  let X := z • A
  let Y := z • B
  let r (Z : H →L[ℂ] H) := NormedSpace.exp Z - (1 + Z + (1 / 2 : ℂ) • Z ^ 2)
  have hz : z ^ 2 = -((s : ℂ) ^ 2) := by
    dsimp only [z]
    rw [mul_pow, Complex.I_sq, mul_neg, mul_one]
  have hX : ‖X‖ = |s| * ‖A‖ := by
    dsimp only [X, z]
    rw [norm_smul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one]
  have hB (D : H →L[ℂ] H) : ‖P * D * P‖ ≤ ‖D‖ := by
    refine (norm_mul_le _ _).trans ?_
    calc
      ‖P * D‖ * ‖P‖ ≤ (‖P‖ * ‖D‖) * ‖P‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖D‖) * 1 := by gcongr <;> exact hP.norm_le P
      _ = ‖D‖ := by rw [one_mul, mul_one]
  have hY : ‖Y‖ ≤ ‖X‖ := by
    dsimp only [Y, X]
    rw [norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hB A) (norm_nonneg _)
  have hexpand : P * (NormedSpace.exp X - 1) * P - (NormedSpace.exp Y - 1) +
      ((s : ℂ) ^ 2 / 2) • (((1 - P) * A * P).adjoint * ((1 - P) * A * P)) =
        P * r X * P - r Y := by
    rw [← quadratic_compression_loss A P hA hP]
    have hquad (T : H →L[ℂ] H) : (1 / 2 : ℂ) • (z • T) ^ 2 =
        -(((s : ℂ) ^ 2 / 2) • T ^ 2) := by
      rw [smul_pow, smul_smul, hz, mul_neg, neg_smul, one_div, div_eq_mul_inv, mul_comm (2⁻¹ : ℂ)]
    simp only [r, X, Y, hquad, add_mul, mul_add, sub_mul, mul_sub, mul_neg, neg_mul,
      smul_mul_assoc, mul_smul_comm, B, smul_sub]
    abel
  change ‖P * (NormedSpace.exp X - 1) * P - (NormedSpace.exp Y - 1) +
      ((s : ℂ) ^ 2 / 2) • (((1 - P) * A * P).adjoint * ((1 - P) * A * P))‖ ≤ _
  rw [hexpand, ← hX]
  have hrY : ‖r Y‖ ≤ ‖X‖ ^ 3 * Real.exp ‖X‖ / 6 := by
    refine (exp_sub_quadratic_norm_le Y).trans ?_
    gcongr
  calc
    _ ≤ ‖P * r X * P‖ + ‖r Y‖ := norm_sub_le _ _
    _ ≤ (‖X‖ ^ 3 * Real.exp ‖X‖ / 6) + (‖X‖ ^ 3 * Real.exp ‖X‖ / 6) :=
      add_le_add ((hB (r X)).trans (exp_sub_quadratic_norm_le X)) hrY
    _ = _ := by ring

omit [CompleteSpace H] in
/-- A real cross inner product makes the imaginary linear contribution and
the real quadratic contribution orthogonal for the squared norm. -/
theorem norm_I_smul_add_sq_of_inner_im_eq_zero (x y : H) (h : (⟪x,y⟫_ℂ).im = 0) :
    ‖Complex.I • x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have hre : (⟪Complex.I • x, y⟫_ℂ).re = 0 := by
    rw [inner_smul_left, Complex.conj_I, neg_mul, Complex.neg_re, Complex.I_mul_re, h, neg_zero, neg_zero]
  rw [norm_add_sq (𝕜 := ℂ), norm_smul, Complex.norm_I, one_mul]
  change ‖x‖ ^ 2 + 2 * (⟪Complex.I • x, y⟫_ℂ).re + ‖y‖ ^ 2 = _
  rw [hre, mul_zero, add_zero]


end QG.Scalar.Scattering
