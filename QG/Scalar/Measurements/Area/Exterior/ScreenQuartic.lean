import QG.Boson.TensorTests.Screen
import QG.Scalar.Measurements.Area.Exterior.PlaneGram

/-! The Cartesian coordinate projection of a rank-one transverse tensor. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Boson.TensorTests
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Area.Exterior

open private kronecker momentumSquare momentumSquare_ne plane tensorCoeff
  from QG.Boson.TensorTests.Screen

theorem screenCoordinate_real (a b : Component) (k : Space3) :
    (screenCoordinate a k b).im = 0 := by
  rcases a with ⟨x, y⟩ | a <;> rcases b with ⟨i, j⟩ | b
  all_goals simp [screenCoordinate, apply_ite Complex.im]

theorem screenCoordinate_rescale (a b : Component) {s : ℝ} (hs : s ≠ 0) (k : Space3) :
    screenCoordinate a (s • k) b = screenCoordinate a k b := by
  by_cases hk : k = 0
  · simp [hk]
  have hM : momentumSquare (s • k) = s ^ 2 * momentumSquare k := by
    unfold momentumSquare
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  have h (i j : Axis) : plane (s • k) i j = plane k i j := by
    unfold plane
    simp only [PiLp.smul_apply, smul_eq_mul, hM]
    field_simp [hs, momentumSquare_ne hk]
  rcases a with ⟨i,j⟩ | a <;> rcases b with ⟨l,m⟩ | b
  · simp [screenCoordinate, smul_ne_zero hs hk, hk, tensorCoeff, h]
  all_goals rfl

theorem screenCoordinate_positiveRescale (a b : Component) {s : ℝ} (hs : 0 < s) (k : Space3) :
    screenCoordinate a (s • k) b = screenCoordinate a k b :=
  screenCoordinate_rescale a b hs.ne' k

theorem screenCoordinate_even (a b : Component) (k : Space3) :
    screenCoordinate a (-k) b = screenCoordinate a k b := by
  simpa only [neg_one_smul] using screenCoordinate_rescale a b (neg_ne_zero.mpr one_ne_zero) k

private theorem screenCoordinate_norm_le_one (a b : Component) (k : Space3) :
    ‖screenCoordinate a k b‖ ≤ 1 := by
  by_cases hk : k = 0
  · subst k
    rcases a with ⟨_, _⟩ | _ <;> rcases b with ⟨_, _⟩ | _ <;> simp [screenCoordinate]
  have h := screenCoordinate_pair hk (screenCoordinate_screen a k) a
  have he (j : Component) : conj (screenCoordinate a k j) * screenCoordinate a k j =
      (‖screenCoordinate a k j‖ ^ 2 : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  simp_rw [he, ← Complex.ofReal_sum] at h
  have hn := congrArg norm h
  rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hn
  have hle (j : Component) : ‖screenCoordinate a k j‖ ^ 2 ≤ ‖screenCoordinate a k a‖ := by
    rw [← hn]
    exact Finset.single_le_sum (fun l _ => sq_nonneg ‖screenCoordinate a k l‖) (Finset.mem_univ j)
  have ha : ‖screenCoordinate a k a‖ ≤ 1 := by
    by_contra! h
    exact (not_lt_of_ge (hle a))
      (by simpa [pow_two] using mul_lt_mul_of_pos_left h (zero_lt_one.trans h))
  exact le_of_sq_le_sq ((hle b).trans (by simpa using ha)) zero_le_one

theorem screenCoordinate_norm_le_ten (i j : Axis) (k : Space3) (a : Component) :
    ‖screenCoordinate (tt i j) k a‖ ≤ 10 :=
  (screenCoordinate_norm_le_one _ _ _).trans (by norm_num)

private theorem real_inner_sum (k d : Space3) :
    ⟪k, d⟫_ℝ = ∑ i, k i * d i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem sum_plane_pair {k : Space3} (hk : k ≠ 0) (d : Space3) :
    (∑ a, ∑ i, d a * d i * plane k a i) = planeGram k d / ‖k‖^2 := by
  have hD : ∑ a, ∑ i, d a * d i * kronecker a i = ‖d‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [kronecker, mul_ite, eq_comm (a := a), pow_two]
  have hP : ∑ a, ∑ i, (d a * k a) * (d i * k i) = ⟪k, d⟫_ℝ^2 := by
    rw [real_inner_sum, pow_two]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, mul_comm (d _) (k _)]
  have hTerm (a i : Axis) : d a * d i * plane k a i =
      d a * d i * kronecker a i - (d a * k a) * (d i * k i) / ‖k‖^2 := by
    rw [plane, EuclideanSpace.real_norm_sq_eq k]
    change _ = d a * d i * kronecker a i - (d a * k a) * (d i * k i) / momentumSquare k
    ring
  simp_rw [hTerm, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [hD, hP, planeGram]
  field_simp [norm_ne_zero_iff.mpr hk]

private theorem sum_paired (A : Axis → Axis → ℝ) :
    (∑ a, ∑ b, ∑ i, ∑ j, A a i * A b j) = (∑ a, ∑ i, A a i)^2 := by
  calc
    _ = ∑ a, ∑ i, ∑ b, ∑ j, A a i * A b j :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]

private theorem screenQuartic_real {k : Space3} (hk : k ≠ 0) (d : Space3) :
    2 * ‖k‖^4 * (∑ a, ∑ b, ∑ i, ∑ j, d a * d b * d i * d j * tensorCoeff k a b i j) =
      (planeGram k d)^2 := by
  let A (a i : Axis) := d a * d i * plane k a i
  have hA : (∑ a, ∑ i, A a i) = planeGram k d / ‖k‖^2 := sum_plane_pair hk d
  have hTerm (a b i j : Axis) :
      d a * d b * d i * d j * tensorCoeff k a b i j =
        (A a i * A b j + A b i * A a j - A a b * A i j)/2 := by
    simp only [tensorCoeff, A]
    ring
  have hSwap : (∑ a, ∑ b, ∑ i, ∑ j, A b i * A a j) = (∑ a, ∑ i, A a i)^2 := by
    rw [Finset.sum_comm]
    exact sum_paired A
  have hGroup : (∑ a, ∑ b, ∑ i, ∑ j, A a b * A i j) = (∑ a, ∑ i, A a i)^2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
  simp_rw [hTerm, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_paired A, hSwap, hGroup, hA]
  field_simp [norm_ne_zero_iff.mpr hk]
  ring

/-- The four Cartesian legs contracted with the original complex screen
coordinate give the squared Gram area. -/
theorem screenCoordinate_quartic {k : Space3} (hk : k ≠ 0) (d : Space3) :
    2 * (‖k‖ : ℂ)^4 *
      (∑ a : Axis, ∑ b : Axis, ∑ i : Axis, ∑ j : Axis,
        (d a : ℂ) * d b * d i * d j * screenCoordinate (tt a b) k (tt i j)) =
      (planeGram k d : ℂ)^2 := by
  simp only [tt, screenCoordinate, ite_eq_right hk]
  exact_mod_cast screenQuartic_real hk d

end QG.Scalar.Measurements.Area.Exterior
