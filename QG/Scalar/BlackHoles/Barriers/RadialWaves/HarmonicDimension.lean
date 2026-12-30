import QG.Scalar.BlackHoles.Barriers.RadialWaves.HarmonicPolynomials

/-! Dimension of the homogeneous harmonic polynomials by polynomial Cauchy data. -/

noncomputable section

open MvPolynomial
open QG.ScalarModel

namespace QG.Scalar.Barriers

private abbrev CauchyExponent (l : ℕ) :=
  {d : Fin 3 →₀ ℕ // d.degree = l ∧ d 2 < 2}

private def cauchyExponentIndex (l : ℕ) : CauchyExponent l → Fin (l + 1) ⊕ Fin l :=
  fun d => if hz : d.val 2 = 0 then .inl ⟨d.val 0, by
    have hd := d.property.1
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hd
    omega⟩ else .inr ⟨d.val 0, by
    have hd := d.property.1
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hd
    omega⟩

private theorem cauchyExponentIndex_injective (l : ℕ) :
    Function.Injective (cauchyExponentIndex l) := by
  intro d e h
  have hd := d.property.1
  have he := e.property.1
  have hd2 := d.property.2
  have he2 := e.property.2
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hd he
  unfold cauchyExponentIndex at h
  split at h <;> split at h
  all_goals try cases h
  all_goals
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    fin_cases i <;> simp_all <;> omega

private def cauchyCoefficients (l : ℕ) : HarmonicPolynomial l →ₗ[ℝ] (CauchyExponent l → ℝ) where
  toFun P d := P.val.val.coeff d.val
  map_add' P Q := by
    funext d
    rfl
  map_smul' a P := by
    funext d
    exact coeff_smul d.val a P.val.val

private theorem coeff_eq_zero_of_cauchy {l : ℕ} (P : HarmonicPolynomial l)
    (h : cauchyCoefficients l P = 0) : P = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  apply MvPolynomial.ext
  have hzero : polynomialLaplacian P.val.val = 0 :=
    congrArg Subtype.val (show homogeneousLaplacian l P.val = 0 from P.property)
  suffices allCoeff : ∀ n, ∀ d : Fin 3 →₀ ℕ, d 2 = n → P.val.val.coeff d = 0 by
    intro d
    change P.val.val.coeff d = 0
    exact allCoeff (d 2) d rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d hd
    by_cases hs : d.degree = l
    · by_cases hn : d 2 < 2
      · exact congrFun h ⟨d, hs, hn⟩
      · let m := d - Finsupp.single 2 2
        have hm : m + Finsupp.single 2 1 + Finsupp.single 2 1 = d := by
          apply Finsupp.ext
          intro i
          by_cases hi : i = 2
          · subst i
            simp [m]
            omega
          · simp [m, Finsupp.single_eq_of_ne hi]
        have hother (i : Fin 3) (hi : i ≠ 2) :
            P.val.val.coeff (m + Finsupp.single i 1 + Finsupp.single i 1) = 0 := by
          apply ih _ _ _ rfl
          simp [m, Finsupp.single_eq_of_ne (Ne.symm hi), ← hd]
          omega
        have hz := congrArg (fun A : CartesianPolynomial => A.coeff m) hzero
        simp only [polynomialLaplacian_apply, Fin.sum_univ_three, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, coeff_pderiv, AddMonoidAlgebra.coeff_zero] at hz
        change _ = (0 : ℝ) at hz
        rw [hother 0 (by decide), hother 1 (by decide), hm] at hz
        simp only [zero_mul, zero_add] at hz
        let m' : Fin 3 →₀ ℕ := m + Finsupp.single 2 1
        have hn1 : (m' 2 : ℝ) + 1 ≠ 0 := by positivity
        have hn2 : (m 2 : ℝ) + 1 ≠ 0 := by positivity
        exact (mul_eq_zero.mp (mul_eq_zero.mp hz |>.resolve_right hn2)).resolve_right hn1
    · by_contra hh
      have hp : P.val.val.IsHomogeneous l := P.val.property
      apply hs
      rw [Finsupp.degree_eq_weight_one]
      exact hp hh

/-- Each degree has exactly `2*l+1` linearly independent real harmonic polynomials. -/
theorem finrank_harmonicPolynomial (l : ℕ) :
    Module.finrank ℝ (HarmonicPolynomial l) = 2 * l + 1 := by
  let : Fintype (CauchyExponent l) :=
    Fintype.ofInjective _ (cauchyExponentIndex_injective l)
  apply le_antisymm _ (finrank_harmonicPolynomial_lower l)
  have hInj : Function.Injective (cauchyCoefficients l) := by
    intro P Q hpq
    apply sub_eq_zero.mp
    apply coeff_eq_zero_of_cauchy
    rw [map_sub, hpq, sub_self]
  calc
    Module.finrank ℝ (HarmonicPolynomial l) ≤
        Module.finrank ℝ (CauchyExponent l → ℝ) :=
      (cauchyCoefficients l).finrank_le_finrank_of_injective hInj
    _ = Fintype.card (CauchyExponent l) := Module.finrank_pi ℝ
    _ ≤ Fintype.card (Fin (l + 1) ⊕ Fin l) :=
      Fintype.card_le_of_injective _ (cauchyExponentIndex_injective l)
    _ = 2 * l + 1 := by simp; omega

end QG.Scalar.Barriers
