import QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation

/-! Two proper rotations that reverse the pole axis and resolve its two tensor coordinates. -/

noncomputable section

open QG.ScalarModel QG.Scalar.Binding
open scoped ComplexConjugate InnerProductSpace Matrix

namespace QG.Scalar.Scattering

open BindingSourceRotation BindingInternalRotation
open private spatial_axis from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
open private spatialMatrix from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceRotation
open private tensorPart tensorPart_symm tensorPart_trace normalRow from QG.Boson.Boost.Fibre

/-- The spatial spin action on one fibre. -/
def poleSpin (R : Space3 ≃ₗᵢ[ℝ] Space3) (v : Fibre) : Fibre :=
  fun i => ∑ j, spinEntry R i j * v j

/-- The spin action after conjugating the fibre coordinates. -/
def poleAnti (R : Space3 ≃ₗᵢ[ℝ] Space3) (v : Fibre) : Fibre :=
  poleSpin R (fun a => conj (v a))

theorem poleSpin_scalar (R : Space3 ≃ₗᵢ[ℝ] Space3) (v : Fibre) :
    poleSpin R v sc = v sc := by
  simp [poleSpin, spinEntry, Fintype.sum_sum_type, sc]

theorem poleAnti_scalar (R : Space3 ≃ₗᵢ[ℝ] Space3) (v : Fibre) :
    poleAnti R v sc = conj (v sc) :=
  poleSpin_scalar R _

private theorem poleSpin_tensor (R : Space3 ≃ₗᵢ[ℝ] Space3) (v : Fibre) :
    tensorPart (poleSpin R v) = spatialMatrix R * tensorPart v * (spatialMatrix R)ᵀ := by
  ext i j
  simp only [poleSpin, Fintype.sum_sum_type, Fintype.sum_prod_type, spinEntry, tt, zero_mul,
    Finset.sum_const_zero, add_zero, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
    spatialMatrix, tensorPart, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

private theorem poleSpin_tt (R : Space3 ≃ₗᵢ[ℝ] Space3) (v : Fibre) (i j : Axis) :
    poleSpin R v (tt i j) =
      ∑ r, ∑ s, (R (axis r) i : ℂ) * (R (axis s) j : ℂ) * v (tt r s) := by
  simp [poleSpin, spinEntry, tt, Fintype.sum_sum_type, Fintype.sum_prod_type]

private theorem inner_axis_coord (i : Axis) (p : Space3) : ⟪axis i, p⟫_ℝ = p i := by
  simp [PiLp.inner_apply, axis, PiLp.single_apply]

private theorem poleSpin_gram (R : Space3 ≃ₗᵢ[ℝ] Space3) :
    (spatialMatrix R)ᵀ * spatialMatrix R = 1 := by
  ext r s
  have h : (∑ i, R (axis r) i * R (axis s) i) = if r = s then 1 else 0 := by
    have he : axis s r = if r = s then 1 else 0 := by simp [axis]
    rw [← he, ← inner_axis_coord, ← R.inner_map_map, PiLp.inner_apply]
    simp only [Real.inner_apply]
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, spatialMatrix, Matrix.of_apply,
    Matrix.one_apply, Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
    Complex.ofReal_zero, Complex.ofReal_one] using congrArg Complex.ofReal h

private theorem poleSpin_normal (R : Space3 ≃ₗᵢ[ℝ] Space3) (p : Space3) :
    normalRow (R p) * spatialMatrix R = normalRow p := by
  ext u r
  have h : (∑ i, (R p) i * R (axis r) i) = p r := by
    rw [← inner_axis_coord r, ← R.inner_map_map, PiLp.inner_apply]
    simp only [Real.inner_apply, mul_comm]
  simpa only [Matrix.mul_apply, spatialMatrix, normalRow, Matrix.of_apply, Complex.ofReal_sum,
    Complex.ofReal_mul] using congrArg Complex.ofReal h

theorem poleSpin_screen (R : Space3 ≃ₗᵢ[ℝ] Space3) {p : Space3} {v : Fibre}
    (hv : Screen p v) : Screen (R p) (poleSpin R v) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : (tensorPart (poleSpin R v))ᵀ = tensorPart (poleSpin R v) := by
      rw [poleSpin_tensor, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
        tensorPart_symm hv, Matrix.mul_assoc]
    intro i j
    exact congrArg (fun M : Matrix Axis Axis ℂ => M j i) h
  · change (tensorPart (poleSpin R v)).trace = 0
    rw [poleSpin_tensor, Matrix.trace_mul_comm, ← Matrix.mul_assoc, poleSpin_gram, one_mul,
      tensorPart_trace hv]
  · have h : normalRow p * tensorPart v = 0 := by
      ext u j
      exact hv.2.2 j
    have ht : normalRow (R p) * tensorPart (poleSpin R v) = 0 := by
      rw [poleSpin_tensor, ← Matrix.mul_assoc, ← Matrix.mul_assoc, poleSpin_normal, h,
        Matrix.zero_mul]
    intro j
    exact congrArg (fun M : Matrix Unit Axis ℂ => M () j) ht

private theorem poleScreen_conj {p : Space3} {v : Fibre}
    (hv : Screen p v) : Screen p (fun a => conj (v a)) := by
  refine ⟨fun i j => congrArg conj (hv.1 i j), ?_, fun j => ?_⟩
  · simpa only [map_sum, map_zero] using congrArg conj hv.2.1
  · simpa only [map_sum, map_mul, Complex.conj_ofReal, map_zero] using congrArg conj (hv.2.2 j)

theorem poleAnti_screen (R : Space3 ≃ₗᵢ[ℝ] Space3) {p : Space3} {v : Fibre}
    (hv : Screen p v) : Screen (R p) (poleAnti R v) :=
  poleSpin_screen R (poleScreen_conj hv)

private theorem poleScreen_neg {p : Space3} {v : Fibre} (hv : Screen p v) : Screen (-p) v := by
  refine ⟨hv.1, hv.2.1, fun j => ?_⟩
  simp only [PiLp.neg_apply, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib, hv.2.2, neg_zero]

private def turnAMatrix : Matrix Axis Axis ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]

/-- The half-turn about the first transverse axis. -/
def poleTurnA : VacancySO3 := by
  refine ⟨turnAMatrix, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' Axis ℝ).mpr ?_, ?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [turnAMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [Matrix.det_fin_three]
    norm_num [turnAMatrix]

private def turnCoeff : ℝ := 1 / Real.sqrt 2

private theorem turnCoeff_sq : turnCoeff ^ 2 = 1 / 2 := by
  rw [turnCoeff, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_pow]

private def turnBMatrix : Matrix Axis Axis ℝ :=
  !![turnCoeff, turnCoeff, 0; turnCoeff, -turnCoeff, 0; 0, 0, -1]

/-- The half-turn about the transverse axis at angle π / 8 to the first axis. -/
def poleTurnB : VacancySO3 := by
  refine ⟨turnBMatrix, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' Axis ℝ).mpr ?_, ?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [turnBMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [turnCoeff_sq]
  · rw [Matrix.det_fin_three]
    simp [turnBMatrix]
    nlinarith [turnCoeff_sq]

theorem poleTurnA_axis : spatial poleTurnA (axis 2) = -axis 2 := by
  ext i
  rw [spatial_axis]
  fin_cases i <;> norm_num [poleTurnA, turnAMatrix, axis, PiLp.neg_apply]

theorem poleTurnB_axis : spatial poleTurnB (axis 2) = -axis 2 := by
  ext i
  rw [spatial_axis]
  fin_cases i <;> norm_num [poleTurnB, turnBMatrix, axis, PiLp.neg_apply]

theorem poleTurnA_screen {v : Fibre} (hv : Screen (axis 2) v) :
    Screen (axis 2) (poleAnti (spatial poleTurnA) v) := by
  have h := poleAnti_screen (spatial poleTurnA) hv
  rw [poleTurnA_axis] at h
  simpa only [neg_neg] using poleScreen_neg h

theorem poleTurnB_screen {v : Fibre} (hv : Screen (axis 2) v) :
    Screen (axis 2) (poleAnti (spatial poleTurnB) v) := by
  have h := poleAnti_screen (spatial poleTurnB) hv
  rw [poleTurnB_axis] at h
  simpa only [neg_neg] using poleScreen_neg h

private theorem pole_axis_row {v : Fibre} (hv : Screen (axis 2) v) (j : Axis) :
    v (tt 2 j) = 0 := by
  simpa [axis, Fin.sum_univ_three] using hv.2.2 j

private theorem pole_axis_col {v : Fibre} (hv : Screen (axis 2) v) (i : Axis) :
    v (tt i 2) = 0 :=
  (hv.1 i 2).trans (pole_axis_row hv i)

private theorem pole_axis_diag {v : Fibre} (hv : Screen (axis 2) v) :
    v (tt 1 1) = -v (tt 0 0) := by
  have h := hv.2.1
  rw [Fin.sum_univ_three, pole_axis_row hv 2, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

theorem screen_ext_axis (v w : Fibre) (hv : Screen (axis 2) v) (hw : Screen (axis 2) w)
    (hsc : v sc = w sc) (h00 : v (tt 0 0) = w (tt 0 0)) (h01 : v (tt 0 1) = w (tt 0 1)) :
    v = w := by
  funext a
  rcases a with ⟨i, j⟩ | ⟨⟩
  · change v (tt i j) = w (tt i j)
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact h00
      | exact h01
      | exact (hv.1 1 0).trans (h01.trans (hw.1 1 0).symm)
      | exact (pole_axis_diag hv).trans ((congrArg Neg.neg h00).trans (pole_axis_diag hw).symm)
      | exact (pole_axis_row hv _).trans (pole_axis_row hw _).symm
      | exact (pole_axis_col hv _).trans (pole_axis_col hw _).symm
  · exact hsc

theorem poleTurnA_pair (v : Fibre) :
    (poleAnti (spatial poleTurnA) v (tt 0 0), poleAnti (spatial poleTurnA) v (tt 0 1)) =
      (conj (v (tt 0 0)), -conj (v (tt 0 1))) := by
  simp [poleAnti, poleSpin_tt, Fin.sum_univ_three, spatial_axis, poleTurnA, turnAMatrix]

theorem poleTurnB_pair {v : Fibre} (hv : Screen (axis 2) v) :
    (poleAnti (spatial poleTurnB) v (tt 0 0), poleAnti (spatial poleTurnB) v (tt 0 1)) =
      (conj (v (tt 0 1)), conj (v (tt 0 0))) := by
  have hs : (turnCoeff : ℂ) ^ 2 = 1 / 2 := by
    simpa only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      using congrArg Complex.ofReal turnCoeff_sq
  apply Prod.ext <;>
    simp [poleAnti, poleSpin_tt, Fin.sum_univ_three, spatial_axis, poleTurnB, turnBMatrix,
      hv.1 1 0, pole_axis_diag hv] <;>
    ring_nf <;> rw [hs] <;> ring

end QG.Scalar.Scattering
