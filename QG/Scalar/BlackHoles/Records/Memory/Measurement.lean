import QG.Scalar.BlackHoles.Records.Memory.Spectral

noncomputable section
open InnerProductSpace
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open QG.ScalarModel QG.Recognition

variable {H : Hilbert} {ι : Type} [Fintype ι]

/-- The outcome probability for the projective measurement in an orthonormal basis. -/
def basisProb (ρ : State H) (b : OrthonormalBasis ι ℂ H.E) (i : ι) : ℝ :=
  (ρ.read (outer (b i) (b i))).re

theorem basisProb_nonneg (ρ : State H) (b : OrthonormalBasis ι ℂ H.E) (i : ι) :
    0 ≤ basisProb ρ b i := by
  rw [basisProb, ← densityOperator_entry]
  exact (densityOperator_positive ρ).re_inner_nonneg_right (b i)

theorem basisProb_sum (ρ : State H) (b : OrthonormalBasis ι ℂ H.E) :
    ∑ i, basisProb ρ b i = 1 := by
  have h : (∑ i, outer (b i) (b i)) = (1 : Op H) := by
    apply ContinuousLinearMap.ext
    intro x
    simpa only [sum_apply, outer, rankOne_apply, one_apply_eq_self] using b.sum_repr' x
  change (∑ i, (readFunctional ρ (outer (b i) (b i))).re) = 1
  rw [← Complex.re_sum, ← map_sum, h]
  change (ρ.read 1).re = 1
  rw [readOne, Complex.one_re]

/-- A common basis measurement contracts the unhalved predual distance. -/
theorem basisProb_dist (ρ σ : State H) (b : OrthonormalBasis ι ℂ H.E) :
    ∑ i, |basisProb ρ b i - basisProb σ b i| ≤ predual ρ σ := by
  let d (i : ι) := basisProb ρ b i - basisProb σ b i
  let c (i : ι) : ℝ := if 0 ≤ d i then 1 else -1
  let T : Op H := ∑ i, (c i : ℂ) • outer (b i) (b i)
  have hc (i : ι) : ‖(c i : ℂ)‖ = 1 := by
    by_cases hi : 0 ≤ d i <;> simp [c, hi]
  have hcoord (x : H.E) (i : ι) :
      ⟪b i, T x⟫_ℂ = (c i : ℂ) * ⟪b i, x⟫_ℂ := by
    simpa only [T, sum_apply, smul_apply, outer, rankOne_apply, smul_smul] using
      b.orthonormal.inner_right_fintype (fun j => (c j : ℂ) * ⟪b j, x⟫_ℂ) i
  have hnorm : ‖T‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound T zero_le_one
    intro x
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← b.sum_sq_norm_inner_right (T x), ← b.sum_sq_norm_inner_right x]
    exact (Finset.sum_congr rfl fun i _ => by rw [hcoord, norm_mul, hc, one_mul]).le
  have hread (τ : State H) : (τ.read T).re = ∑ i, c i * basisProb τ b i := by
    change (readFunctional τ (∑ i, (c i : ℂ) • outer (b i) (b i))).re = _
    rw [map_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rfl
  calc
    _ = (ρ.read T - σ.read T).re := by
      rw [Complex.sub_re, hread, hread, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_sub]
      change |d i| = c i * d i
      by_cases hi : 0 ≤ d i
      · simp [c, hi, abs_of_nonneg hi]
      · simp [c, hi, abs_of_neg (lt_of_not_ge hi)]
    _ ≤ ‖ρ.read T - σ.read T‖ := Complex.re_le_norm _
    _ ≤ predual ρ σ := by simpa only [one_mul] using predualBound ρ σ zero_lt_one hnorm

theorem basisProb_of_read (ρ : State H) (b : OrthonormalBasis ι ℂ H.E) (p : ι → ℝ)
    (hr : ∀ T : Op H, ρ.read T = ∑ j, (p j : ℂ) * ⟪b j, T (b j)⟫_ℂ) (i : ι) :
    basisProb ρ b i = p i := by
  have h (j : ι) : ⟪b j, outer (b i) (b i) (b j)⟫_ℂ = if j = i then 1 else 0 := by
    by_cases hj : j = i
    · subst j
      simp only [outer, rankOne_apply, b.inner_eq_one, one_smul, ite_true]
    · rw [outer, rankOne_apply, b.inner_eq_zero (Ne.symm hj), zero_smul, inner_zero_right,
        ite_eq_right hj]
  rw [basisProb, hr]
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Complex.ofReal_re]

end QG.Scalar.Records
