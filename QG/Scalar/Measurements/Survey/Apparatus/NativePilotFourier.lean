import QG.Canonical.NativeNetwork
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Parseval for the actual zero-indexed arm and the same native phase register. -/

noncomputable section
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory.NativePilotAdmission

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations QG.Recognition

private def phase {n : ℕ} (m j : Fin n) : ℂ := cis (-2 * Real.pi * m.val * j.val / n)

private theorem phase_orthogonal {n : ℕ} (j k : Fin n) :
    (∑ m, conj (phase m j) * phase m k) = if j = k then (n : ℂ) else 0 := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let d : ℤ := (j.val : ℤ) - k.val
  let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (n : ℂ))
  have hterm (m : Fin n) : conj (phase m j) * phase m k = z ^ m.val := by
    simp only [phase, cis, z, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, ← Complex.exp_add, ← Complex.exp_nat_mul, d]
    congr 1
    push_cast
    ring
  have hpow : z ^ n = 1 := by
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_int_mul_two_pi_mul_I d using 2
    field_simp [hnC]
  simp only [hterm]
  by_cases h : j = k
  · subst k
    simp [z, d]
  · have hz : z ≠ 1 := by
      intro he
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp he
      have hcancel : 2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) =
          (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * (q : ℂ)) :=
        ((div_eq_iff hnC).mp hq).trans (by ring)
      have hdiv : (n : ℤ) ∣ d := ⟨q, by exact_mod_cast (mul_left_cancel₀ Complex.two_pi_I_ne_zero hcancel)⟩
      have hsmall : |d| < (n : ℤ) := by
        have hj : (j.val : ℤ) < n := by exact_mod_cast j.isLt
        have hk : (k.val : ℤ) < n := by exact_mod_cast k.isLt
        exact abs_lt.mpr ⟨by dsimp [d]; omega, by dsimp [d]; omega⟩
      apply h
      apply Fin.ext
      have hd := Int.eq_zero_of_abs_lt_dvd hdiv hsmall
      dsimp [d] at hd
      omega
    have hg := geom_sum_mul z n
    rw [hpow, sub_self] at hg
    rw [ite_eq_right h, Fin.sum_univ_eq_sum_range]
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hz)

private theorem column_parseval {K : Hilbert} {n : ℕ} (v : Fin n → K.E) :
    (∑ m : Fin n, ‖∑ j, phase m j • v j‖ ^ 2) = n * ∑ j, ‖v j‖ ^ 2 := by
  have h : (∑ m : Fin n, ⟪∑ j, phase m j • v j, ∑ j, phase m j • v j⟫_ℂ) =
      (n : ℂ) * ∑ j, ⟪v j, v j⟫_ℂ := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [mul_comm (phase _ j) ((starRingEnd ℂ) _), ← Finset.sum_mul, phase_orthogonal]
    simp [ite_mul]
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re, zero_mul, sub_zero] using congrArg Complex.re h

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}

/-- The physical weights and coherent readout preserve the norm of every
incoming field vector for any unitary sector trajectories. -/
theorem arm_normalized (a : Arm w L) (U : Fin a.P → ℝ → Unitary x.H x.H) (v : x.H.E) :
    ∑ m ∈ Finset.range a.P, ‖NativePilot.armBranch a U m v‖ ^ 2 = ‖v‖ ^ 2 := by
  let q (j : Fin a.P) : x.H.E := ((a.weights j / Real.sqrt a.P : ℝ) : ℂ) • U j (L*a.stop) v
  rw [← Fin.sum_univ_eq_sum_range]
  have h (m : Fin a.P) : NativePilot.armBranch a U m.val v = ∑ j, phase m j • q j := by
    simp only [NativePilot.armBranch, ite_eq_left m.isLt, sum_apply, smul_apply,
      q, phase, smul_smul, mul_comm (cis _)]
    rfl
  simp only [h, column_parseval, q, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, LinearIsometryEquiv.norm_map, div_pow, Real.sq_sqrt (Nat.cast_nonneg a.P)]
  have hn : (a.P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.levels_positive.ne'
  simp only [← Finset.sum_mul, ← Finset.sum_div, a.normalized.1]
  field_simp [hn]

end QG.Scalar.Laboratory.NativePilotAdmission
