import QG.Oscillator.Bopp
import QG.Oscillator.Weights

/-! Faithfulness of polynomial Weyl quantization on the algebraic Hermite core. -/

noncomputable section

open MvPolynomial

namespace QG.Oscillator

open ScalarModel

variable {n : ℕ} {hbar : ℝ}

private theorem degree_pderiv_lt (P : PhasePoly n) (v : Variable n)
    (hp : 0 < P.totalDegree) : (pderiv v P).totalDegree < P.totalDegree := by
  rw [totalDegree]
  refine (Finset.sup_lt_iff hp).mpr fun m hm => ?_
  have hm' : m + Finsupp.single v 1 ∈ P.support := by
    rw [mem_support_iff, coeff_pderiv] at hm
    exact mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have h := le_totalDegree hm'
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index (by rfl)] at h
  exact Nat.lt_of_succ_le h

private theorem eq_C_of_partial_zero (P : PhasePoly n) (h : ∀ v : Variable n, pderiv v P = 0) :
    P = C (P.coeff 0) := by
  classical
  ext m
  by_cases hm : m = 0
  · simp [hm, coeff_C]
  have hmne : ∃ v : Variable n, m v ≠ 0 := by
    by_contra! hv
    exact hm (Finsupp.ext hv)
  obtain ⟨v, hv⟩ := hmne
  have hstep : Finsupp.single v 1 ≤ m :=
    Finsupp.single_le_iff.mpr (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hv))
  have hc : (pderiv v P).coeff (m - Finsupp.single v 1) = 0 :=
    congrArg (fun Q : PhasePoly n => Q.coeff (m - Finsupp.single v 1)) (h v)
  rw [coeff_pderiv, tsub_add_cancel_of_le hstep] at hc
  let e : Variable n →₀ ℕ := m - Finsupp.single v 1
  have hp : (e v : ℂ) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (e v)
  simpa [coeff_C, Ne.symm hm] using (mul_eq_zero.mp hc).resolve_right hp

private theorem weyl_pderiv_eq_zero (hh : 0 < hbar) {P : PhasePoly n}
    (hP : weyl hbar P = 0) (v : Variable n) : weyl hbar (pderiv v P) = 0 := by
  let a : ℂ := Complex.I * (hbar : ℂ) / 2
  have ha : a ≠ 0 := div_ne_zero
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hh.ne')) two_ne_zero
  have hleft (w : Variable n) : weyl hbar (leftLetter hbar w P) = 0 := by
    rw [weyl_leftLetter, hP, mul_zero]
  have hright (w : Variable n) : weyl hbar (rightLetter hbar w P) = 0 := by
    rw [weyl_rightLetter, hP, zero_mul]
  have separate {Q T : PhasePoly n} (h₁ : weyl hbar (Q + a • T) = 0)
      (h₂ : weyl hbar (Q - a • T) = 0) : weyl hbar T = 0 := by
    have h : weyl hbar ((Q + a • T) - (Q - a • T)) = 0 := by rw [map_sub, h₁, h₂, sub_zero]
    rw [show (Q + a • T) - (Q - a • T) = (2 * a) • T by rw [mul_smul, two_smul]; abel,
      map_smul] at h
    exact (smul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero ha)
  cases v with
  | inl i =>
    exact separate (by simpa only [rightLetter_p_apply] using hright (.inr i))
      (by simpa only [leftLetter_p_apply] using hleft (.inr i))
  | inr i =>
    exact separate (by simpa only [leftLetter_q_apply] using hleft (.inl i))
      (by simpa only [rightLetter_q_apply] using hright (.inl i))

private theorem eq_zero_of_weyl_C_eq_zero (c : ℂ) (h : weyl hbar (C c : PhasePoly n) = 0) :
    (C c : PhasePoly n) = 0 := by
  rw [show (C c : PhasePoly n) = c • 1 by simp [smul_eq_C_mul], map_smul, weyl_one] at h
  rw [(smul_eq_zero.mp h).resolve_right one_ne_zero, map_zero]

/-- Positive Planck parameter gives a faithful Weyl quantization of polynomial symbols. -/
theorem weyl_injective (hh : 0 < hbar) : Function.Injective (weyl (n := n) hbar) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro P
  induction hdeg : P.totalDegree using Nat.strong_induction_on generalizing P with
  | h k ih =>
    intro hP
    have hC : P = C (P.coeff 0) := by
      by_cases hdegree : P.totalDegree = 0
      · exact totalDegree_eq_zero_iff_eq_C.mp hdegree
      · refine eq_C_of_partial_zero P fun v => ?_
        exact ih _ ((degree_pderiv_lt P v (Nat.pos_of_ne_zero hdegree)).trans_eq hdeg)
          (pderiv v P) rfl (weyl_pderiv_eq_zero hh hP v)
    rw [hC] at hP ⊢
    exact eq_zero_of_weyl_C_eq_zero _ hP

/-- The Hermite realization of a polynomial state is injective. -/
theorem core_injective {H : Hilbert} (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) :
    Function.Injective (core hh U) := by
  let b := polyBasis hh U
  have heq : (core hh U) ∘ (b : Occupation n → CorePoly n) =
      fun m => core hh U (unitPoly hh U m) := by
    funext m
    change core hh U (polyBasis hh U m) = _
    rw [polyBasis_apply]
  have hi : LinearIndependent ℂ ((core hh U) ∘ (b : Occupation n → CorePoly n)) := by
    rw [heq]
    exact (unitPoly_orthonormal hh U).linearIndependent
  intro p q hpq
  apply b.repr.injective
  apply linearIndependent_iff_injective_finsuppLinearCombination.mp hi
  rw [Finsupp.linearCombination_linear_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    b.linearCombination_repr, b.linearCombination_repr]
  exact hpq

end QG.Oscillator
