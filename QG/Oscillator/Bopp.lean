import QG.Oscillator.Jordan

/-! First-order differential formulas for left and right Weyl multiplication. -/

noncomputable section

open MvPolynomial

namespace QG.Oscillator
open ScalarModel

variable {n : ℕ} {hbar : ℝ}

private def conjugateLetter : Variable n → Variable n := Sum.elim Sum.inr Sum.inl

private def commutatorFactor (hbar : ℝ) : Variable n → ℂ :=
  Sum.elim (fun _ => Complex.I * (hbar : ℂ)) (fun _ => -(Complex.I * (hbar : ℂ)))

private def commutatorSymbol (hbar : ℝ) (v : Variable n) : Module.End ℂ (PhasePoly n) :=
  commutatorFactor hbar v • (pderiv (conjugateLetter v)).toLinearMap

private theorem letter_commutator (v w : Variable n) :
    polyOp hbar v * polyOp hbar w - polyOp hbar w * polyOp hbar v =
      (if conjugateLetter v = w then commutatorFactor hbar v else 0) • (1 : CoreOp n) := by
  cases v with
  | inl i =>
    cases w with
    | inl j =>
      simp only [conjugateLetter, Sum.elim_inl, reduceCtorEq, ite_false, zero_smul, sub_eq_zero]
      apply LinearMap.ext
      intro P
      simp only [Module.End.mul_apply, polyOp_q, mul_left_comm]
    | inr j => simpa only [conjugateLetter, Sum.elim_inl, Sum.inr.injEq, commutatorFactor] using
        (qp_commutator (hbar := hbar) i j)
  | inr i =>
    cases w with
    | inl j =>
      rw [← neg_sub, qp_commutator]
      simp only [conjugateLetter, Sum.elim_inr, Sum.inl.injEq, commutatorFactor]
      by_cases hij : i = j
      · simpa only [hij, ite_true] using
          (neg_smul (Complex.I * (hbar : ℂ)) (1 : CoreOp n)).symm
      · simp [hij, Ne.symm hij]
    | inr j =>
      simp only [conjugateLetter, Sum.elim_inr, reduceCtorEq, ite_false, zero_smul, sub_eq_zero]
      exact pp_commute i j

private theorem commutator_mul (A B T : CoreOp n) :
    A * (B * T) - (B * T) * A = (A * B - B * A) * T + B * (A * T - T * A) := by
  simp only [sub_mul, mul_sub, mul_assoc]
  abel

private theorem commutator_jordan (A B T : CoreOp n) (c : ℂ) (hc : A * B - B * A = c • 1) :
    A * jordan B T - jordan B T * A = c • T + jordan B (A * T - T * A) := by
  rw [jordan_apply, jordan_apply, mul_smul_comm, smul_mul_assoc,
    ← smul_sub ((2 : ℂ)⁻¹) (A * (B * T + T * B)) ((B * T + T * B) * A), mul_add, add_mul,
    add_sub_add_comm, commutator_mul A B T, commutator_mul A T B, hc,
    smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  rw [show c • T + B * (A * T - T * A) + ((A * T - T * A) * B + c • T) =
    (c • T + c • T) + (B * (A * T - T * A) + (A * T - T * A) * B) by abel,
    smul_add, ← two_smul ℂ (c • T), smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

private theorem commutatorSymbol_X_mul (v w : Variable n) (P : PhasePoly n) :
    commutatorSymbol hbar v (X w * P) =
      (if conjugateLetter v = w then commutatorFactor hbar v else 0) • P +
        X w * commutatorSymbol hbar v P := by
  have hX : pderiv (conjugateLetter v) (X w : PhasePoly n) = if conjugateLetter v = w then 1 else 0 := by
    simp only [pderiv_X, Pi.single_apply, eq_comm]
  simp only [commutatorSymbol, LinearMap.smul_apply, Derivation.coeFn_coe, pderiv_mul,
    hX, smul_add, mul_smul_comm]
  by_cases h : conjugateLetter v = w <;> simp [h]

private theorem weyl_commutator (v : Variable n) (P : PhasePoly n) :
    polyOp hbar v * weyl hbar P - weyl hbar P * polyOp hbar v = weyl hbar (commutatorSymbol hbar v P) := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    have hC : weyl hbar (C z : PhasePoly n) = z • 1 := by
      rw [show (C z : PhasePoly n) = z • 1 by simp [smul_eq_C_mul], map_smul, weyl_one]
    rw [hC, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_self]
    simp [commutatorSymbol]
  | add P Q hP hQ =>
    simp only [map_add, mul_add, add_mul, add_sub_add_comm, hP, hQ]
  | mul_X P w hP =>
    rw [mul_comm P, weyl_X_mul, commutator_jordan _ _ _ _ (letter_commutator v w), hP,
      commutatorSymbol_X_mul, map_add, map_smul, weyl_X_mul]

/-- The symbol of multiplication by a canonical letter on the left. -/
def leftLetter (hbar : ℝ) (v : Variable n) : Module.End ℂ (PhasePoly n) :=
  LinearMap.mulLeft ℂ (X v) + (2 : ℂ)⁻¹ • commutatorSymbol hbar v

/-- The symbol of multiplication by a canonical letter on the right. -/
def rightLetter (hbar : ℝ) (v : Variable n) : Module.End ℂ (PhasePoly n) :=
  LinearMap.mulLeft ℂ (X v) - (2 : ℂ)⁻¹ • commutatorSymbol hbar v

theorem leftLetter_q_apply (i : Fin n) (P : PhasePoly n) :
    leftLetter hbar (.inl i) P = X (.inl i) * P + (Complex.I * (hbar : ℂ) / 2) • pderiv (.inr i) P := by
  simp only [leftLetter, commutatorSymbol, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.mulLeft_apply, Derivation.coeFn_coe, smul_smul, commutatorFactor, conjugateLetter,
    Sum.elim_inl, div_eq_mul_inv, mul_comm (2 : ℂ)⁻¹]

theorem leftLetter_p_apply (i : Fin n) (P : PhasePoly n) :
    leftLetter hbar (.inr i) P = X (.inr i) * P - (Complex.I * (hbar : ℂ) / 2) • pderiv (.inl i) P := by
  simp only [leftLetter, commutatorSymbol, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.mulLeft_apply, Derivation.coeFn_coe, commutatorFactor, conjugateLetter, Sum.elim_inr]
  rw [smul_smul, mul_neg, neg_smul, div_eq_mul_inv, mul_comm (2 : ℂ)⁻¹, sub_eq_add_neg]

theorem rightLetter_q_apply (i : Fin n) (P : PhasePoly n) :
    rightLetter hbar (.inl i) P = X (.inl i) * P - (Complex.I * (hbar : ℂ) / 2) • pderiv (.inr i) P := by
  simp only [rightLetter, commutatorSymbol, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.mulLeft_apply, Derivation.coeFn_coe, smul_smul, commutatorFactor, conjugateLetter,
    Sum.elim_inl, div_eq_mul_inv, mul_comm (2 : ℂ)⁻¹]

theorem rightLetter_p_apply (i : Fin n) (P : PhasePoly n) :
    rightLetter hbar (.inr i) P = X (.inr i) * P + (Complex.I * (hbar : ℂ) / 2) • pderiv (.inl i) P := by
  simp only [rightLetter, commutatorSymbol, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.mulLeft_apply, Derivation.coeFn_coe, commutatorFactor, conjugateLetter, Sum.elim_inr]
  rw [smul_smul, mul_neg, neg_smul, div_eq_mul_inv, mul_comm (2 : ℂ)⁻¹, sub_neg_eq_add]

theorem weyl_leftLetter (v : Variable n) (P : PhasePoly n) :
    weyl hbar (leftLetter hbar v P) = polyOp hbar v * weyl hbar P := by
  simp only [leftLetter, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply,
    map_add, map_smul, weyl_X_mul, jordan_apply, ← weyl_commutator]
  rw [← smul_add, show polyOp hbar v * weyl hbar P + weyl hbar P * polyOp hbar v +
    (polyOp hbar v * weyl hbar P - weyl hbar P * polyOp hbar v) =
      (2 : ℂ) • (polyOp hbar v * weyl hbar P) by rw [two_smul]; abel,
    smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

theorem weyl_rightLetter (v : Variable n) (P : PhasePoly n) :
    weyl hbar (rightLetter hbar v P) = weyl hbar P * polyOp hbar v := by
  simp only [rightLetter, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply,
    map_sub, map_smul, weyl_X_mul, jordan_apply, ← weyl_commutator]
  rw [← smul_sub ((2 : ℂ)⁻¹)
    (polyOp hbar v * weyl hbar P + weyl hbar P * polyOp hbar v)
    (polyOp hbar v * weyl hbar P - weyl hbar P * polyOp hbar v),
    show polyOp hbar v * weyl hbar P + weyl hbar P * polyOp hbar v -
    (polyOp hbar v * weyl hbar P - weyl hbar P * polyOp hbar v) =
      (2 : ℂ) • (weyl hbar P * polyOp hbar v) by rw [two_smul]; abel,
    smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- The symbol of multiplication by a creation operator on the left. -/
def leftCreate (hbar : ℝ) (i : Fin n) : Module.End ℂ (PhasePoly n) :=
  (2 * (scale hbar : ℂ))⁻¹ •
    (leftLetter hbar (.inl i) - Complex.I • leftLetter hbar (.inr i))

/-- The symbol of multiplication by an annihilation operator on the right. -/
def rightDestroy (hbar : ℝ) (i : Fin n) : Module.End ℂ (PhasePoly n) :=
  (2 * (scale hbar : ℂ))⁻¹ •
    (rightLetter hbar (.inl i) + Complex.I • rightLetter hbar (.inr i))

/-- The symbol of multiplication by an annihilation operator on the left. -/
def leftDestroy (hbar : ℝ) (i : Fin n) : Module.End ℂ (PhasePoly n) :=
  (2 * (scale hbar : ℂ))⁻¹ •
    (leftLetter hbar (.inl i) + Complex.I • leftLetter hbar (.inr i))

private theorem create_letters (hh : 0 < hbar) (i : Fin n) :
    (2 * (scale hbar : ℂ))⁻¹ •
      (polyOp hbar (.inl i) - Complex.I • polyOp hbar (.inr i)) = create hbar i := by
  apply LinearMap.ext
  intro p
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, q_ladders hh, p_ladders hh,
    smul_smul, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_smul, sub_neg_eq_add]
  rw [← smul_add, show annihilate hbar i p + create hbar i p +
    (create hbar i p - annihilate hbar i p) = (2 : ℂ) • create hbar i p by
      rw [two_smul]
      abel,
    smul_smul (scale hbar : ℂ) (2 : ℂ), mul_comm (scale hbar : ℂ) 2,
    inv_smul_smul₀ (mul_ne_zero two_ne_zero (scale_ne hh))]

private theorem annihilate_letters (hh : 0 < hbar) (i : Fin n) :
    (2 * (scale hbar : ℂ))⁻¹ •
      (polyOp hbar (.inl i) + Complex.I • polyOp hbar (.inr i)) = annihilate hbar i := by
  apply LinearMap.ext
  intro p
  simp only [LinearMap.smul_apply, LinearMap.add_apply, q_ladders hh, p_ladders hh,
    smul_smul, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_smul]
  rw [← sub_eq_add_neg, ← smul_sub (scale hbar : ℂ) (annihilate hbar i p + create hbar i p)
    (create hbar i p - annihilate hbar i p), show annihilate hbar i p + create hbar i p -
    (create hbar i p - annihilate hbar i p) = (2 : ℂ) • annihilate hbar i p by
      rw [two_smul]
      abel,
    smul_smul (scale hbar : ℂ) (2 : ℂ), mul_comm (scale hbar : ℂ) 2,
    inv_smul_smul₀ (mul_ne_zero two_ne_zero (scale_ne hh))]

theorem weyl_leftCreate (hh : 0 < hbar) (i : Fin n) (P : PhasePoly n) :
    weyl hbar (leftCreate hbar i P) = create hbar i * weyl hbar P := by
  simp only [leftCreate, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub,
    weyl_leftLetter, ← smul_mul_assoc, ← sub_mul, create_letters hh]

theorem weyl_rightDestroy (hh : 0 < hbar) (i : Fin n) (P : PhasePoly n) :
    weyl hbar (rightDestroy hbar i P) = weyl hbar P * annihilate hbar i := by
  simp only [rightDestroy, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add,
    weyl_rightLetter, ← mul_smul_comm, ← mul_add, annihilate_letters hh]

theorem weyl_leftDestroy (hh : 0 < hbar) (i : Fin n) (P : PhasePoly n) :
    weyl hbar (leftDestroy hbar i P) = annihilate hbar i * weyl hbar P := by
  simp only [leftDestroy, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add,
    weyl_leftLetter, ← smul_mul_assoc, ← add_mul, annihilate_letters hh]

private theorem ladder_scale_mul_half_hbar (hh : 0 < hbar) :
    (2 * (scale hbar : ℂ))⁻¹ * ((hbar : ℂ) / 2) = (scale hbar : ℂ) / 2 := by
  rw [← scale_sq hh]
  field_simp [scale_ne hh]

private theorem I_mul_half_hbar :
    Complex.I * (Complex.I * (hbar : ℂ) / 2) = -((hbar : ℂ) / 2) := by
  rw [← mul_div_assoc, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_div]

theorem leftCreate_apply (hh : 0 < hbar) (i : Fin n) (P : PhasePoly n) :
    leftCreate hbar i P =
      (2 * (scale hbar : ℂ))⁻¹ • ((X (.inl i) - Complex.I • X (.inr i)) * P) +
        ((scale hbar : ℂ) / 2) • (Complex.I • pderiv (.inr i) P - pderiv (.inl i) P) := by
  simp only [leftCreate, LinearMap.smul_apply, LinearMap.sub_apply, leftLetter_q_apply,
    leftLetter_p_apply]
  rw [← ladder_scale_mul_half_hbar hh, ← smul_smul, ← smul_add]
  congr 1
  simp only [sub_mul, smul_mul_assoc, smul_sub, smul_smul, I_mul_half_hbar, neg_smul]
  module

theorem rightDestroy_apply (hh : 0 < hbar) (i : Fin n) (P : PhasePoly n) :
    rightDestroy hbar i P =
      (2 * (scale hbar : ℂ))⁻¹ • ((X (.inl i) + Complex.I • X (.inr i)) * P) -
        ((scale hbar : ℂ) / 2) • (pderiv (.inl i) P + Complex.I • pderiv (.inr i) P) := by
  simp only [rightDestroy, LinearMap.smul_apply, LinearMap.add_apply, rightLetter_q_apply,
    rightLetter_p_apply]
  rw [← ladder_scale_mul_half_hbar hh, ← smul_smul, ← smul_sub]
  congr 1
  simp only [add_mul, smul_mul_assoc, smul_add, smul_smul, I_mul_half_hbar, neg_smul]
  module

end QG.Oscillator
