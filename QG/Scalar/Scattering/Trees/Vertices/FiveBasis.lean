import QG.Scalar.Scattering.Trees.Vertices.Reconstruct
import QG.Scalar.Scattering.Trees.Vertices.Shape

noncomputable section
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

private theorem five_basis_axis_apply (i j : Axis) : axis i j = if j = i then 1 else 0 := by
  simp [axis, PiLp.single_apply]

private theorem reconstruct_plus_axis2 (k b : Space3) (hk : k 2 = 0) (hb : b 2 = 0)
    (hperp : k 0 * b 0 + k 1 * b 1 = 0) (hunit : b 0 ^ 2 + b 1 ^ 2 = 1) :
    (∑ a : Component, conj (traceWith (basisMode k a).1 (plusMode (axis 2) b).1) •
      basisMode k a) = plusMode (axis 2) b := by
  unfold plusMode
  apply reconstruct_tensor
  · intro i j
    simp only [Matrix.of_apply]
    rw [mul_comm (axis 2 i), mul_comm (b i)]
  · simp only [Matrix.of_apply, ← Finset.sum_div, Finset.sum_sub_distrib, Fin.sum_univ_three]
    norm_num [five_basis_axis_apply, hb, ← pow_two, hunit]
  · intro j
    have term (i : Axis) :
        k i * ((axis 2 i * axis 2 j - b i * b j) / Real.sqrt 2) =
          ((k i * axis 2 i) * axis 2 j - (k i * b i) * b j) / Real.sqrt 2 := by
      ring
    have haxis : (∑ i, k i * axis 2 i) = 0 := by
      simp [five_basis_axis_apply, hk]
    have hcross : (∑ i, k i * b i) = 0 := by
      simpa [Fin.sum_univ_three, hb] using hperp
    simp_rw [Matrix.of_apply, term, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.sum_mul, haxis, hcross, zero_mul, sub_zero, zero_div]

theorem reconstruct_five (d η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) 1) (l : Fin 3) :
    (∑ a : Component,
      conj (traceWith (basisMode (fiveOut d η l) a).1 (fiveScreen η (.inr l)).1) •
        basisMode (fiveOut d η l) a) = fiveScreen η (.inr l) := by
  let recoilAxis (t : ℝ) : Space3 :=
    (1 + (1 - η))⁻¹ • ((1 - (1 - η)) • axis 0 + t • axis 1)
  let b : Space3 :=
    ![axis 0, recoilAxis (2 * Real.sqrt (1 - η)), recoilAxis (-2 * Real.sqrt (1 - η))] l
  have hscreen : fiveScreen η (.inr l) = plusMode (axis 2) b := by
    fin_cases l <;> rfl
  rw [hscreen]
  apply reconstruct_plus_axis2
  · fin_cases l <;>
      norm_num [fiveOut, fiveShape, signedLegs, nullVec, five_basis_axis_apply,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  · fin_cases l <;>
      norm_num [b, recoilAxis, five_basis_axis_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  · fin_cases l <;>
      norm_num [fiveOut, fiveShape, signedLegs, nullVec, b, recoilAxis, five_basis_axis_apply,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul] <;> ring
  · have hden : (1 + (1 - η)) ≠ 0 := by linarith [hη.2]
    have hroot := Real.sq_sqrt (sub_nonneg.mpr hη.2.le)
    fin_cases l <;>
      norm_num [b, recoilAxis, five_basis_axis_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    all_goals
      field_simp [hden]
      nlinarith only [hroot]

end QG.Scalar.Scattering
