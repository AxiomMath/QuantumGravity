import QG.Scalar.Scattering.Trees.Vertices.TreeWardMomentum

/-! Ward covector estimates for signed null pairs with fixed energy margins. -/

noncomputable section
open scoped InnerProductSpace
open Set

namespace QG.Scalar.Scattering
open ScalarModel

private theorem derivativeTime (P : Four) :
    Complex.I * momentumCovector P 0 = -(Complex.I * (P.1 : ℂ)) := by
  simp [momentumCovector_eq, wardSign, at4]

private theorem derivativeSpace (P : Four) (i : Axis) :
    Complex.I * momentumCovector P i.succ = Complex.I * (P.2 i : ℂ) := by
  simp [momentumCovector_eq, wardSign, at4]

private theorem nullSpatialSq (P : Four) (hP : minkowski P P = 0) :
    ‖P.2‖ ^ 2 = P.1 ^ 2 := by
  rw [minkowski, real_inner_self_eq_norm_sq] at hP
  nlinarith only [hP]

private theorem nullPairSquare (P Q : Four)
    (hP : minkowski P P = 0) (hQ : minkowski Q Q = 0) :
    minkowski (P + Q) (P + Q) = 2 * minkowski P Q := by
  simp only [minkowski, Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right] at *
  rw [real_inner_comm Q.2 P.2]
  nlinarith only [hP, hQ]

private theorem nullSpatialDifferenceSq (P Q : Four) (hP₀ : P.1 ≠ 0)
    (hP : minkowski P P = 0) (hQ : minkowski Q Q = 0) :
    ‖Q.2 - (Q.1 / P.1) • P.2‖ ^ 2 = -(Q.1 / P.1) * minkowski (P + Q) (P + Q) := by
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm P.2 Q.2, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, nullSpatialSq P hP, nullSpatialSq Q hQ,
    nullPairSquare P Q hP hQ, minkowski]
  field_simp [hP₀]
  ring

private theorem wardDotDerivatives (P Q : Four) :
    wardDot (fun i => Complex.I * momentumCovector P i)
        (fun i => Complex.I * momentumCovector Q i) = -(minkowski P Q : ℂ) := by
  calc
    _ = -wardDot (momentumCovector P) (momentumCovector Q) := by
      unfold wardDot
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        _ = (Complex.I * Complex.I) *
            (wardSign i * momentumCovector P i * momentumCovector Q i) := by ring
        _ = _ := by rw [Complex.I_mul_I, neg_one_mul]
    _ = _ := by
      rw [wardDot_momentumCovector, Fin.sum_univ_succ]
      simp only [momentumCovector_eq, wardSign, Fin.succ_ne_zero, ite_true, ite_false, at4,
        Fin.cases_zero, Fin.cases_succ, minkowski, PiLp.inner_apply, RCLike.inner_apply',
        starRingEnd_apply, star_trivial, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_neg, Complex.ofReal_sum]
      ring_nf

/-- The estimates are uniform over signs and directions for null vectors with
absolute energies in `[δ, 1]`. The covector coordinates use the complex norm,
and the factor for the matched difference depends only on `δ`. -/
theorem fastNullPair_bounds {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ P Q : Four, minkowski P P = 0 → minkowski Q Q = 0 →
      |P.1| ∈ Icc δ 1 → |Q.1| ∈ Icc δ 1 →
      let p := fun i => Complex.I * momentumCovector P i
      let q := fun i => Complex.I * momentumCovector Q i
      let h := Real.sqrt |minkowski (P + Q) (P + Q)|
      δ ≤ ‖p 0‖ ∧ (∀ i, ‖p i‖ ≤ 1) ∧
        (∀ i, ‖q i - q 0 / p 0 * p i‖ ≤ L * h) ∧ ‖wardDot p q‖ ≤ h ^ 2 := by
  let L := max 1 (Real.sqrt (1 / δ))
  have hL : 1 ≤ L := le_max_left _ _
  refine ⟨L, hL, ?_⟩
  intro P Q hP hQ hPt hQt p q h
  have hPAbs : 0 < |P.1| := hδ.trans_le hPt.1
  have hP₀ : P.1 ≠ 0 := abs_pos.mp hPAbs
  have hTime : ‖p 0‖ = |P.1| := by
    dsimp only [p]
    rw [derivativeTime, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
  have hp₀ : p 0 ≠ 0 := norm_pos_iff.mp (hTime.symm ▸ hPAbs)
  have hRatio : q 0 / p 0 = (↑(Q.1 / P.1) : ℂ) := by
    apply (div_eq_iff hp₀).mpr
    dsimp only [p, q]
    rw [derivativeTime, derivativeTime, Complex.ofReal_div]
    have hPc : (P.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP₀
    field_simp [hPc]
  have hPnorm : ‖P.2‖ = |P.1| :=
    (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (by rw [sq_abs, nullSpatialSq P hP])
  let d := Q.2 - (Q.1 / P.1) • P.2
  have hSq : ‖d‖ ^ 2 = -(Q.1 / P.1) * minkowski (P + Q) (P + Q) :=
    nullSpatialDifferenceSq P Q hP₀ hP hQ
  have hSize : ‖d‖ ≤ L * h := by
    have hQuot : |Q.1| / |P.1| ≤ 1 / δ :=
      (div_le_div_of_nonneg_right hQt.2 hPAbs.le).trans
        (div_le_div_of_nonneg_left zero_le_one hδ hPt.1)
    calc
      ‖d‖ = Real.sqrt (‖d‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (|Q.1| / |P.1|) * h := by
        rw [← abs_of_nonneg (sq_nonneg ‖d‖), hSq, abs_mul, abs_neg, abs_div,
          Real.sqrt_mul (div_nonneg (abs_nonneg _) hPAbs.le)]
      _ ≤ L * h := mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hQuot).trans
        (le_max_right _ _)) (Real.sqrt_nonneg _)
  refine ⟨hTime.symm ▸ hPt.1, ?_, ?_, ?_⟩
  · refine Fin.cases (hTime.symm ▸ hPt.2) fun i => ?_
    have hi := PiLp.norm_apply_le P.2 i
    dsimp only [p]
    rw [derivativeSpace, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    exact hi.trans (hPnorm.trans_le hPt.2)
  · refine Fin.cases ?_ (fun i => ?_)
    · rw [div_mul_cancel₀ _ hp₀, sub_self, norm_zero]
      exact mul_nonneg (zero_le_one.trans hL) (Real.sqrt_nonneg _)
    · have hi : q i.succ - q 0 / p 0 * p i.succ = Complex.I * (d i : ℂ) := by
        rw [hRatio]
        dsimp only [q, p, d]
        rw [derivativeSpace, derivativeSpace]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          Complex.ofReal_sub, Complex.ofReal_mul]
        ring
      rw [hi, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      exact (PiLp.norm_apply_le d i).trans hSize
  · dsimp only [p, q, h]
    rw [wardDotDerivatives, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      Real.sq_sqrt (abs_nonneg _), nullPairSquare P Q hP hQ, abs_mul,
      show |(2 : ℝ)| = 2 by norm_num]
    linarith only [abs_nonneg (minkowski P Q)]

/-- Two past-directed temporal coordinates add with the same sign. -/
theorem fastNullPair_negativeTime_sum {δ : ℝ} (P Q : Four)
    (hP : P.1 ≤ -δ) (hQ : Q.1 ≤ -δ) :
    2 * δ ≤ ‖Complex.I * momentumCovector P 0 + Complex.I * momentumCovector Q 0‖ := by
  rw [derivativeTime, derivativeTime, ← neg_add, ← mul_add, ← Complex.ofReal_add,
    norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (show 2 * δ ≤ -(P.1 + Q.1) by linarith only [hP, hQ]).trans (neg_le_abs _)

end QG.Scalar.Scattering
