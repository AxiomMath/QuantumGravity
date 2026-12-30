import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A two-sided derivative bound with a scalar primitive for the rate. -/

noncomputable section
open Set
open scoped RealInnerProductSpace

namespace QG.Scalar.Geometry

/-- A norm differential inequality on a closed interval integrates with the
increment of a scalar primitive. Either endpoint can supply the initial norm. -/
theorem norm_le_exp_abs_sub_of_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f f' : ℝ → E} {W W' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hW : ∀ t ∈ Icc a b, HasDerivAt W (W' t) t)
    (hbound : ∀ t ∈ Icc a b, ‖f' t‖ ≤ W' t * ‖f t‖) :
    ‖f b‖ ≤ Real.exp |W b - W a| * ‖f a‖ ∧
    ‖f a‖ ≤ Real.exp |W b - W a| * ‖f b‖ := by
  let G : ℝ → ℝ → ℝ := fun k t => Real.exp (k * W t) * ‖f t‖ ^ 2
  have hG (k : ℝ) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (G k) (Real.exp (k * W t) *
        (k * W' t * ‖f t‖ ^ 2 + 2 * ⟪f t, f' t⟫)) t := by
    convert (((hW t ht).const_mul k).exp.mul (hf t ht).norm_sq) using 1
    ring
  have hc (k : ℝ) : ContinuousOn (G k) (Icc a b) :=
    fun t ht => (hG k t ht).continuousAt.continuousWithinAt
  have hd (k : ℝ) : DifferentiableOn ℝ (G k) (interior (Icc a b)) :=
    fun t ht => (hG k t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hI (t : ℝ) (ht : t ∈ Icc a b) : |⟪f t, f' t⟫| ≤ W' t * ‖f t‖ ^ 2 := calc
    _ ≤ ‖f' t‖ * ‖f t‖ := (abs_real_inner_le_norm _ _).trans_eq (mul_comm _ _)
    _ ≤ (W' t * ‖f t‖) * ‖f t‖ := mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)
    _ = _ := by ring
  have hdec : AntitoneOn (G (-2)) (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hc _) (hd _) fun t ht => ?_
    rw [(hG _ _ (interior_subset ht)).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by
      linarith only [(abs_le.mp (hI t (interior_subset ht))).2])
  have hinc : MonotoneOn (G 2) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hc _) (hd _) fun t ht => ?_
    rw [(hG _ _ (interior_subset ht)).deriv]
    exact mul_nonneg (Real.exp_pos _).le (by
      linarith only [(abs_le.mp (hI t (interior_subset ht))).1])
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have forward := hdec ha hb hab
  have backward := hinc ha hb hab
  have hcancel (x y : ℝ) (U V : ℝ)
      (h : Real.exp (-2 * x) * U ≤ Real.exp (-2 * y) * V) :
      U ≤ Real.exp (2 * (x - y)) * V := by
    have he := mul_le_mul_of_nonneg_left h (Real.exp_pos (2 * x)).le
    simp only [← mul_assoc, ← Real.exp_add] at he
    rw [show 2 * x + -2 * x = 0 by ring, Real.exp_zero, one_mul,
      show 2 * x + -2 * y = 2 * (x - y) by ring] at he
    exact he
  have hnorm {u v d : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ^ 2 ≤ Real.exp (2 * d) * v ^ 2) :
      u ≤ Real.exp |d| * v := by
    refine ((sq_le_sq₀ hu (mul_nonneg (Real.exp_pos d).le hv)).mp ?_).trans ?_
    · simpa only [mul_pow, show (2 : ℝ) = (↑(2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul] using h
    · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_abs_self d)) hv
  refine ⟨hnorm (norm_nonneg _) (norm_nonneg _) (hcancel (W b) (W a) _ _ forward), ?_⟩
  have hrev : ‖f a‖ ^ 2 ≤ Real.exp (2 * ((-W a) - (-W b))) * ‖f b‖ ^ 2 := by
    apply hcancel
    simpa only [G, mul_neg, neg_neg, neg_mul] using backward
  rw [neg_sub_neg] at hrev
  exact hnorm (norm_nonneg _) (norm_nonneg _) hrev

end QG.Scalar.Geometry
