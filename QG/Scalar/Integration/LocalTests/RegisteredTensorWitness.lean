import QG.Scalar.Integration.LocalTests.RegisteredTensorProfile

/-! A nonzero tensor channel on each closed incident band. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredTensor

open ScalarModel Boson.TensorTests Fields.ScalarConversion

open private lowUpper_le four_le_annulusLower annulusWidth_pos from
  QG.Scalar.Fields.Occupation.ScalarConversion
open private tensorCoeff plane kronecker momentumSquare from QG.Boson.TensorTests.Screen

set_option autoImplicit false

private def planar (x t : ℝ) : Space3 := WithLp.toLp 2 ![x, t, 0]

private theorem planar_norm_sq (x t : ℝ) : ‖planar x t‖ ^ 2 = x ^ 2 + t ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  norm_num [planar]

private theorem planar_overlap (x t : ℝ) (ht : 0 < t) :
    overlap (planar x t) (planar x (-t)) (fun _ => tt 2 2) =
      ((1 / 4 + (x ^ 2 - t ^ 2) ^ 2 / (4 * (x ^ 2 + t ^ 2) ^ 2) : ℝ) : ℂ) := by
  have hk : planar x t ≠ 0 := by
    intro h
    have hc := congrArg (fun k : Space3 => k 1) h
    exact ht.ne' (by simpa [planar] using hc)
  have hl : planar x (-t) ≠ 0 := by
    intro h
    have hc := congrArg (fun k : Space3 => k 1) h
    exact (neg_ne_zero.mpr ht.ne') (by simpa [planar] using hc)
  have hd : x ^ 2 + t ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg x) (pow_pos ht 2)).ne'
  simp only [overlap, Fin.sum_univ_three, tt, screenCoordinate, ite_eq_right hk, ite_eq_right hl,
    ← Complex.ofReal_mul, ← Complex.ofReal_add]
  apply congrArg Complex.ofReal
  norm_num [tensorCoeff, plane, kronecker, momentumSquare, planar, Fin.sum_univ_three]
  field_simp [hd]
  ring

private theorem planar_contraction (x t : ℝ) :
    contraction (axialTensor 1 0) (planar x t) = (t : ℂ) ^ 2 := by
  norm_num [contraction, axialTensor, planar, Fin.sum_univ_three, tt, pow_two]

theorem raw_witness {a : ℝ} (ha : 0 < a) {j : ℕ} {p : Space3}
    (hp : p ∈ closedLowBand a j) :
    ∃ (k : Space3) (s : Spins 2), raw a j (‖p‖ • axis 0) k (axialTensor 1 0) s ≠ 0 := by
  let r := annulusLower a j + annulusWidth a j / 2
  let x := ‖p‖ / 2
  have hw := annulusWidth_pos ha j
  have hl := four_le_annulusLower ha j
  have hpr := hp.2.trans (lowUpper_le ha j)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxr : x < r := by dsimp [x, r]; linarith
  have hr : 0 < r := hx.trans_lt hxr
  have hdiff : 0 < r ^ 2 - x ^ 2 :=
    sub_pos.mpr ((sq_lt_sq₀ hx hr.le).mpr hxr)
  let t := Real.sqrt (r ^ 2 - x ^ 2)
  have ht : 0 < t := Real.sqrt_pos.2 hdiff
  have ht_sq : t ^ 2 = r ^ 2 - x ^ 2 := Real.sq_sqrt hdiff.le
  have hnorm (u : ℝ) (hu : u ^ 2 = t ^ 2) : ‖planar x u‖ = r := by
    apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
    rw [planar_norm_sq, hu, ht_sq]
    ring
  have hann (u : ℝ) (hu : u ^ 2 = t ^ 2) : planar x u ∈ annulus a j := by
    change annulusLower a j < ‖planar x u‖ ∧ ‖planar x u‖ < annulusUpper a j
    rw [hnorm u hu]
    unfold annulusUpper
    dsimp [r]
    constructor <;> linarith
  have hsecond : ‖p‖ • axis 0 - planar x t = planar x (-t) := by
    ext i
    fin_cases i <;> norm_num [x, axis, EuclideanSpace.single, PiLp.single_apply, planar]
    ring
  refine ⟨planar x t, fun _ => tt 2 2, ?_⟩
  rw [raw, hsecond, planar_contraction, planar_contraction, planar_overlap x t ht]
  have hb := mul_pos (bump_pos ha (hann t rfl)) (bump_pos ha (hann (-t) (by ring)))
  have hc : (t : ℂ) ^ 2 + ((-t : ℝ) : ℂ) ^ 2 ≠ 0 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (add_pos (pow_pos ht 2) (by simpa using pow_pos ht 2)).ne'
  have ho : 0 < (1 / 4 + (x ^ 2 - t ^ 2) ^ 2 / (4 * (x ^ 2 + t ^ 2) ^ 2) : ℝ) := by
    exact add_pos_of_pos_of_nonneg (by norm_num) (by positivity)
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne') hc)
    (Complex.ofReal_ne_zero.mpr ho.ne')

end QG.Scalar.Integration.RegisteredTensor
