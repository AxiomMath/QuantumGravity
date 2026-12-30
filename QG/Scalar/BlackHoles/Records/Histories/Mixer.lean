import QG.ScalarModel.BlackHoles.Contacts
import QG.Scalar.BlackHoles.Records.Histories.Mesh
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.UnitaryGroup

noncomputable section
open scoped Classical ComplexConjugate

namespace QG.Scalar.Records
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven

/-- A full period of an integer-frequency character sums to zero unless the period divides the frequency. -/
theorem sum_fourier_character {n : ℕ} (hn : 0 < n) (m : ℤ) :
    (∑ k : Fin n, cis (2 * Real.pi * (m : ℝ) * ((k.val : ℝ) + 1) / n)) =
      if (n : ℤ) ∣ m then (n : ℂ) else 0 := by
  let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (n : ℂ))
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpow : z ^ n = 1 := by
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_int_mul_two_pi_mul_I m using 2
    field_simp [hnC]
  have hroot : z = 1 ↔ (n : ℤ) ∣ m := by
    change Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (n : ℂ)) = 1 ↔ _
    rw [Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨l, hl⟩
      refine ⟨l, ?_⟩
      have he := (div_eq_iff hnC).mp hl
      have hc : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) =
          (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * (l : ℂ)) := he.trans (by ring)
      exact_mod_cast (mul_left_cancel₀ Complex.two_pi_I_ne_zero hc)
    · rintro ⟨l, hl⟩
      refine ⟨l, (div_eq_iff hnC).mpr ?_⟩
      have hl' : (m : ℂ) = (n : ℂ) * (l : ℂ) := by exact_mod_cast hl
      rw [hl']
      ring
  have hterm (k : Fin n) :
      cis (2 * Real.pi * (m : ℝ) * ((k.val : ℝ) + 1) / n) = z ^ (k.val + 1) := by
    dsimp only [cis, z]
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  simp only [hterm]
  by_cases hm : (n : ℤ) ∣ m
  · simp [hroot.mpr hm, hm, Fintype.card_fin]
  · have hz : z ≠ 1 := fun he => hm (hroot.mp he)
    have hs : (∑ k ∈ Finset.range n, z ^ k) = 0 := by
      have hg := geom_sum_mul z n
      rw [hpow, sub_self] at hg
      exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hz)
    simp only [hm, ite_false, pow_succ, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range, hs, zero_mul]

private theorem cis_mul_conj_cis (a b : ℝ) : cis a * conj (cis b) = cis (a - b) := by
  rw [cis, cis, cis, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem fourier_mul_star {n : ℕ} (j k l : Fin n) :
    fourier n j l * star (fourier n k l) =
      (n : ℂ)⁻¹ * cis (2 * Real.pi * (((j.val : ℤ) - (k.val : ℤ)) : ℝ) * ((l.val : ℝ) + 1) / n) := by
  let a : ℝ := 2 * Real.pi * (j.val + 1) * (l.val + 1) / n
  let b : ℝ := 2 * Real.pi * (k.val + 1) * (l.val + 1) / n
  change cis a / (Real.sqrt n : ℂ) * conj (cis b / (Real.sqrt n : ℂ)) = _
  rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, cis_mul_conj_cis, ← pow_two,
    ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have harg : a - b = 2 * Real.pi * (((j.val : ℤ) - (k.val : ℤ)) : ℝ) * ((l.val : ℝ) + 1) / n := by
    dsimp only [a, b]
    push_cast
    ring
  rw [harg, div_eq_mul_inv, mul_comm]

/-- The shifted indexing in the driven Fourier matrix still gives a unitary matrix. -/
theorem fourier_unitary (n : ℕ) : Matrix.of (fourier n) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext j k
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hdvd : (n : ℤ) ∣ (j.val : ℤ) - (k.val : ℤ) ↔ j = k := by
    constructor
    · intro h
      have hj : (j.val : ℤ) < (n : ℤ) := by exact_mod_cast j.isLt
      have hk : (k.val : ℤ) < (n : ℤ) := by exact_mod_cast k.isLt
      have habs : |(j.val : ℤ) - (k.val : ℤ)| < (n : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
      apply Fin.ext
      exact_mod_cast (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd h habs))
    · rintro rfl
      simp
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, Matrix.of_apply, fourier_mul_star, ← Finset.mul_sum]
  have hsum := sum_fourier_character hn ((j.val : ℤ) - (k.val : ℤ))
  push_cast at hsum ⊢
  rw [hsum]
  by_cases h : j = k
  · rw [ite_eq_left (hdvd.mpr h), ite_eq_left h, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]
  · rw [ite_eq_right (fun hdiv => h (hdvd.mp hdiv)), ite_eq_right h, mul_zero]

private theorem diagonal_cis_unitary {n : ℕ} (f : Fin n → ℝ) :
    Matrix.diagonal (fun i => cis (f i)) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  change cis (f i) * conj (cis (f i)) = 1
  rw [cis_mul_conj_cis, sub_self]
  simp [cis]

/-- Every driven mixer is unitary, with the identity mixer at level zero. -/
theorem mixer_unitary {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
    (t : Schedule F d R s₀) (u : t.Port) (z : Draw t) (s : ℕ) :
    mixer t u z s ∈ Matrix.unitaryGroup (Fin (D d R s)) ℂ := by
  by_cases hs : s = 0
  · rw [mixer, ite_eq_left hs]
    exact (Matrix.unitaryGroup (Fin (D d R s)) ℂ).one_mem
  · let n := D d R s
    let G (k : Fin 3) := Matrix.of (fourier n) * Matrix.diagonal
      (fun r : Fin n => chirp s ((z u).1 k) (r.val + 1))
    have hG (k : Fin 3) : G k ∈ Matrix.unitaryGroup (Fin n) ℂ := by
      apply (Matrix.unitaryGroup (Fin n) ℂ).mul_mem (fourier_unitary n)
      unfold chirp
      exact diagonal_cis_unitary _
    rw [mixer, ite_eq_right hs]
    exact (Matrix.unitaryGroup (Fin n) ℂ).mul_mem
      ((Matrix.unitaryGroup (Fin n) ℂ).mul_mem (hG 2) (hG 1)) (hG 0)

end QG.Scalar.Records
