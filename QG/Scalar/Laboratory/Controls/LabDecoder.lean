import QG.Canonical.Controller

/-! The three printed two-qubit decoder bases. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab

/-- All four decoder columns, including the unrotated empty and failure
letters, are an orthonormal basis for each of the three printed settings. -/
theorem labDecoder_orthonormal (b : Fin 3) (i j : Fin 4) :
    (∑ r, conj (decoderVector b i r) * decoderVector b j r) = if i = j then 1 else 0 := by
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ) < 2)
  fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [decoderVector, Fin.sum_univ_succ, Complex.conj_ofReal, map_div₀, Complex.conj_I] <;>
      field_simp [hn] <;> ring_nf <;> norm_num [h, Complex.I_sq]

/-- The decoder change of coordinates also has orthonormal rows. -/
theorem labDecoder_complete (b : Fin 3) (i j : Fin 4) :
    (∑ r, conj (decoderVector b r i) * decoderVector b r j) = if i = j then 1 else 0 := by
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [decoderVector, Fin.sum_univ_succ, Complex.conj_ofReal, map_div₀, Complex.conj_I] <;>
      field_simp [hn] <;> ring_nf <;> norm_num [h, Complex.I_sq]

end QG.Scalar.Laboratory
