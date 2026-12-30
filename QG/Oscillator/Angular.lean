import QG.Oscillator.Radial

/-! Diagonal moments of the position operator in the one-mode Hermite basis. -/

noncomputable section

open MvPolynomial Finset.HasAntidiagonal
open scoped InnerProductSpace

namespace QG.Oscillator

open ScalarModel

variable {H : Hilbert}

private abbrev oneModeUnit (U : H.E ≃ₗᵢ[ℂ] Osc 1) (n : ℕ) : CorePoly 1 :=
  unitPoly one_pos U (fun _ => n)

private def diagonal (U : H.E ≃ₗᵢ[ℂ] Osc 1) (n : ℕ) : CoreOp 1 →ₗ[ℂ] ℂ where
  toFun T := ⟪core one_pos U (oneModeUnit U n), core one_pos U (T (oneModeUnit U n))⟫_ℂ
  map_add' T S := by simp only [LinearMap.add_apply, map_add, inner_add_right]
  map_smul' c T := by simp only [LinearMap.smul_apply, map_smul, inner_smul_right, smul_eq_mul,
    RingHom.id_apply]

/-- An operator of shift d changes each occupied level by d, with possible zero output. -/
private def Shifts (U : H.E ≃ₗᵢ[ℂ] Osc 1) (d : ℤ) (T : CoreOp 1) : Prop :=
  ∀ n : ℕ, T (oneModeUnit U n) = 0 ∨
    ∃ (m : ℕ) (c : ℂ), (m : ℤ) = (n : ℤ) + d ∧ T (oneModeUnit U n) = c • oneModeUnit U m

private theorem shifts_one (U : H.E ≃ₗᵢ[ℂ] Osc 1) : Shifts U 0 1 := by
  intro n
  exact Or.inr ⟨n, 1, by simp, by simp⟩

private theorem shifts_smul {U : H.E ≃ₗᵢ[ℂ] Osc 1} {d : ℤ} {T : CoreOp 1}
    (hT : Shifts U d T) (c : ℂ) : Shifts U d (c • T) := by
  intro n
  rcases hT n with h | ⟨m, a, hm, h⟩
  · exact Or.inl (by simp [h])
  · exact Or.inr ⟨m, c * a, hm, by simp [h, smul_smul]⟩

private theorem shifts_add {U : H.E ≃ₗᵢ[ℂ] Osc 1} {d : ℤ} {T S : CoreOp 1}
    (hT : Shifts U d T) (hS : Shifts U d S) : Shifts U d (T + S) := by
  intro n
  rcases hT n with ht | ⟨m, a, hm, ht⟩
  · simpa only [LinearMap.add_apply, ht, zero_add] using hS n
  rcases hS n with hs | ⟨l, b, hl, hs⟩
  · exact Or.inr ⟨m, a, hm, by simp [ht, hs]⟩
  have e : l = m := by omega
  subst l
  exact Or.inr ⟨m, a + b, hm, by simp [ht, hs, add_smul]⟩

private theorem shifts_mul {U : H.E ≃ₗᵢ[ℂ] Osc 1} {d e : ℤ} {T S : CoreOp 1}
    (hT : Shifts U d T) (hS : Shifts U e S) : Shifts U (d + e) (T * S) := by
  intro n
  rcases hS n with hs | ⟨m, b, hm, hs⟩
  · exact Or.inl (by simp [Module.End.mul_apply, hs])
  rcases hT m with ht | ⟨l, a, hl, ht⟩
  · exact Or.inl (by simp [Module.End.mul_apply, hs, ht])
  · exact Or.inr ⟨l, b * a, by omega, by simp [Module.End.mul_apply, hs, ht, smul_smul]⟩

private theorem shifts_jordan {U : H.E ≃ₗᵢ[ℂ] Osc 1} {d e : ℤ} {T S : CoreOp 1}
    (hT : Shifts U d T) (hS : Shifts U e S) : Shifts U (d + e) (jordan T S) := by
  rw [jordan_apply]
  have hST : Shifts U (d + e) (S * T) := by
    simpa only [add_comm e d] using shifts_mul hS hT
  exact shifts_smul (shifts_add (shifts_mul hT hS) hST) _

private theorem annihilate_shifts (U : H.E ≃ₗᵢ[ℂ] Osc 1) : Shifts U (-1) (annihilate 1 0) := by
  intro n
  cases n with
  | zero =>
    left
    rw [unitPoly_annihilate]
    simp
  | succ n =>
    right
    refine ⟨n, Real.sqrt (n + 1), by omega, ?_⟩
    rw [unitPoly_annihilate]
    have he : (fun _ : Fin 1 => n + 1) - step 0 = fun _ : Fin 1 => n := by
      ext i
      fin_cases i
      simp
    rw [he]
    push_cast
    rfl

private theorem create_shifts (U : H.E ≃ₗᵢ[ℂ] Osc 1) : Shifts U 1 (create 1 0) := by
  intro n
  right
  refine ⟨n + 1, Real.sqrt (n + 1), by omega, ?_⟩
  rw [unitPoly_create]
  have he : (fun _ : Fin 1 => n) + step 0 = fun _ : Fin 1 => n + 1 := by
    ext i
    fin_cases i
    simp
  rw [he]

private theorem diagonal_of_shift {U : H.E ≃ₗᵢ[ℂ] Osc 1} {d : ℤ} {T : CoreOp 1}
    (hT : Shifts U d T) (hd : d ≠ 0) (n : ℕ) : diagonal U n T = 0 := by
  change ⟪core one_pos U (oneModeUnit U n), core one_pos U (T (oneModeUnit U n))⟫_ℂ = 0
  rcases hT n with h | ⟨m, c, hm, h⟩
  · simp [h]
  rw [h, map_smul, inner_smul_right]
  have hnm : (fun _ : Fin 1 => n) ≠ fun _ : Fin 1 => m := by
    intro e
    have hn := congrFun e (0 : Fin 1)
    change n = m at hn
    omega
  rw [(unitPoly_orthonormal one_pos U).2 hnm, mul_zero]

private abbrev qSymbol : PhasePoly 1 := X (.inl 0)
private abbrev pSymbol : PhasePoly 1 := X (.inr 0)

private def lowerSymbol : PhasePoly 1 := qSymbol + Complex.I • pSymbol
private def raiseSymbol : PhasePoly 1 := qSymbol - Complex.I • pSymbol

private theorem split_qSymbol : qSymbol = (2 : ℂ)⁻¹ • (lowerSymbol + raiseSymbol) := by
  rw [lowerSymbol, raiseSymbol, show qSymbol + Complex.I • pSymbol +
    (qSymbol - Complex.I • pSymbol) = (2 : ℂ) • qSymbol by
      rw [two_smul]
      abel,
    inv_smul_smul₀ (by norm_num)]

private theorem lower_mul_raise : lowerSymbol * raiseSymbol = radiusSq 1 := by
  rw [lowerSymbol, raiseSymbol, smul_eq_C_mul, radiusSq, Fintype.sum_sum_type]
  simp only [Fin.sum_univ_one]
  calc
    _ = qSymbol ^ 2 - (C Complex.I) ^ 2 * pSymbol ^ 2 := by ring
    _ = _ := by rw [← map_pow, Complex.I_sq, map_neg, map_one]; ring

private theorem jordanAction_lower :
    jordanAction 1 lowerSymbol = (2 * (scale 1 : ℂ)) • jordan (annihilate 1 0) := by
  rw [lowerSymbol, map_add, map_smul, jordanAction_X, jordanAction_X,
    ← map_smul (jordan (n := 1)), ← map_add (jordan (n := 1)), ← map_smul (jordan (n := 1))]
  congr 1
  rw [q_op one_pos, p_op one_pos, smul_smul, Complex.I_mul_I, neg_one_smul]
  module

private theorem jordanAction_raise :
    jordanAction 1 raiseSymbol = (2 * (scale 1 : ℂ)) • jordan (create 1 0) := by
  rw [raiseSymbol, map_sub, map_smul, jordanAction_X, jordanAction_X,
    ← map_smul (jordan (n := 1)), ← map_sub (jordan (n := 1)), ← map_smul (jordan (n := 1))]
  congr 1
  rw [q_op one_pos, p_op one_pos, smul_smul, Complex.I_mul_I, neg_one_smul]
  module

private theorem jordanAction_pow_shifts {U : H.E ≃ₗᵢ[ℂ] Osc 1} {P : PhasePoly 1} {d : ℤ}
    (hP : ∀ {T : CoreOp 1} {e : ℤ}, Shifts U e T → Shifts U (d + e) (jordanAction 1 P T))
    (a : ℕ) {T : CoreOp 1} {e : ℤ} (hT : Shifts U e T) :
    Shifts U ((a : ℤ) * d + e) (jordanAction 1 (P ^ a) T) := by
  induction a with
  | zero => simpa using hT
  | succ a ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply]
    convert hP ih using 1
    push_cast
    ring

private theorem weyl_bidegree_shifts (U : H.E ≃ₗᵢ[ℂ] Osc 1) (a b : ℕ) :
    Shifts U ((b : ℤ) - (a : ℤ)) (weyl 1 (lowerSymbol ^ a * raiseSymbol ^ b)) := by
  change Shifts U _ (jordanAction 1 (lowerSymbol ^ a * raiseSymbol ^ b) 1)
  rw [map_mul, Module.End.mul_apply]
  have hl : ∀ {T : CoreOp 1} {e : ℤ}, Shifts U e T →
      Shifts U (-1 + e) (jordanAction 1 lowerSymbol T) := by
    intro T e hT
    rw [jordanAction_lower, LinearMap.smul_apply]
    exact shifts_smul (shifts_jordan (annihilate_shifts U) hT) _
  have hr : ∀ {T : CoreOp 1} {e : ℤ}, Shifts U e T →
      Shifts U (1 + e) (jordanAction 1 raiseSymbol T) := by
    intro T e hT
    rw [jordanAction_raise, LinearMap.smul_apply]
    exact shifts_smul (shifts_jordan (create_shifts U) hT) _
  convert jordanAction_pow_shifts hl a (jordanAction_pow_shifts hr b (shifts_one U)) using 1
  ring

private theorem weyl_qSymbol_pow (s : ℕ) :
    weyl 1 (qSymbol ^ s) = (polyOp (n := 1) 1 (.inl 0)) ^ s := by
  induction s with
  | zero => simpa only [pow_zero] using (weyl_one (n := 1) (hbar := 1))
  | succ s ih =>
    rw [pow_succ' qSymbol, weyl_X_mul (hbar := 1) (Sum.inl 0), ih, jordan_apply,
      ← pow_succ' (polyOp (n := 1) 1 (.inl 0)), ← pow_succ (polyOp (n := 1) 1 (.inl 0)),
      ← two_smul ℂ, inv_smul_smul₀ (by norm_num)]

private theorem diagonal_radial (U : H.E ≃ₗᵢ[ℂ] Osc 1) (n k : ℕ) :
    diagonal U n (weyl 1 (lowerSymbol ^ k * raiseSymbol ^ k)) =
      (radialEigen 1 1 k n : ℂ) := by
  rw [← mul_pow, lower_mul_raise, radial_weight one_pos U]
  change ⟪core one_pos U (oneModeUnit U n),
    core one_pos U (weight one_pos U _ (oneModeUnit U n))⟫_ℂ = _
  rw [weight_unitPoly, map_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, unitPoly_norm]
  simp [level]

private theorem position_expansion (U : H.E ≃ₗᵢ[ℂ] Osc 1) (n s : ℕ) :
    diagonal U n ((polyOp (n := 1) 1 (.inl 0)) ^ s) =
      ((2 : ℂ)⁻¹) ^ s * ∑ p ∈ antidiagonal s,
        (s.choose p.1 : ℂ) * diagonal U n (weyl 1 (lowerSymbol ^ p.1 * raiseSymbol ^ p.2)) := by
  rw [← weyl_qSymbol_pow, split_qSymbol, smul_pow, (Commute.all lowerSymbol raiseSymbol).add_pow']
  simp only [map_smul, map_sum, map_nsmul, smul_eq_mul]
  simp only [nsmul_eq_mul]

theorem position_even (U : H.E ≃ₗᵢ[ℂ] Osc 1) (n k : ℕ) :
    let h := unitPoly one_pos U (fun _ => n)
    let Q := polyOp (n := 1) 1 (.inl 0)
    ⟪core one_pos U h, core one_pos U ((Q ^ (2 * k)) h)⟫_ℂ =
      (((Nat.choose (2 * k) k : ℝ) / 4 ^ k * radialEigen 1 1 k n : ℝ) : ℂ) := by
  change diagonal U n ((polyOp (n := 1) 1 (.inl 0)) ^ (2 * k)) = _
  rw [position_expansion, Finset.sum_eq_single (k, k)]
  · rw [diagonal_radial]
    push_cast
    rw [pow_mul, inv_pow, show (2 : ℂ) ^ 2 = 4 by norm_num, div_eq_mul_inv,
      ← inv_pow (4 : ℂ) k]
    ac_rfl
  · rintro ⟨a, b⟩ hab hne
    have hs : a + b = 2 * k := mem_antidiagonal.mp hab
    have h : (b : ℤ) - (a : ℤ) ≠ 0 := by
      intro e
      have ha : a = k := by omega
      have hb : b = k := by omega
      exact hne (by simp [ha, hb])
    rw [diagonal_of_shift (weyl_bidegree_shifts U a b) h n, mul_zero]
  · intro hk
    exact (hk (mem_antidiagonal.mpr (by change k + k = 2 * k; omega))).elim

theorem position_odd (U : H.E ≃ₗᵢ[ℂ] Osc 1) (n k : ℕ) :
    let h := unitPoly one_pos U (fun _ => n)
    let Q := polyOp (n := 1) 1 (.inl 0)
    ⟪core one_pos U h, core one_pos U ((Q ^ (2 * k + 1)) h)⟫_ℂ = 0 := by
  change diagonal U n ((polyOp (n := 1) 1 (.inl 0)) ^ (2 * k + 1)) = _
  rw [position_expansion, Finset.sum_eq_zero, mul_zero]
  rintro ⟨a, b⟩ hab
  have hs : a + b = 2 * k + 1 := mem_antidiagonal.mp hab
  have h : (b : ℤ) - (a : ℤ) ≠ 0 := by omega
  rw [diagonal_of_shift (weyl_bidegree_shifts U a b) h n, mul_zero]

end QG.Oscillator
