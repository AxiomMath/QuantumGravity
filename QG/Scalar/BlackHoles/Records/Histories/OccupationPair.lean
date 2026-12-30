import QG.Canonical.BlackHoles.GuideOffset
import Mathlib.Data.Nat.Choose.Multinomial

/-! The finite guide occupation pairing is the symmetric-power pairing. -/

noncomputable section
open scoped Classical ComplexConjugate

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open QG.Canonical.GuideOffset

private theorem complex_sqrt_mul_self {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
  rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt hx]

private theorem occupation_pair_term {R : ℝ} (n : ℕ) (a b : Mode R → ℂ)
    {j : Mode R → ℕ} (hj : ∑ m, j m = n) :
    conj (occupationCoefficient a n j) * occupationCoefficient b n j =
      (Nat.multinomial Finset.univ j : ℂ) * ∏ m, (conj (a m) * b m) ^ j m := by
  have hfactor : (∏ m, ((j m).factorial : ℂ)) * (Nat.multinomial Finset.univ j : ℂ) =
      (n.factorial : ℂ) := by
    have h := Nat.multinomial_spec Finset.univ j
    rw [hj] at h
    exact_mod_cast h
  have hden : (∏ m, ((j m).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hterm (m : Mode R) :
      (conj (a m) ^ j m / (Real.sqrt ((j m).factorial : ℝ) : ℂ)) *
        (b m ^ j m / (Real.sqrt ((j m).factorial : ℝ) : ℂ)) =
      (conj (a m) * b m) ^ j m / ((j m).factorial : ℂ) := by
    rw [div_mul_div_comm, ← mul_pow, complex_sqrt_mul_self (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  simp only [occupationCoefficient, ite_eq_left hj, map_mul, map_prod, map_div₀, map_pow,
    Complex.conj_ofReal]
  rw [mul_mul_mul_comm, complex_sqrt_mul_self (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [Finset.prod_div_distrib, mul_div_assoc', div_eq_iff hden, ← hfactor]
  ring

/-- Digit caps strictly above the total count contain every composition of
that count. The paired amplitudes therefore sum to the nth power of the
overlap of the one-particle coefficients. -/
theorem occupationCoefficient_pair {R : ℝ} (c : Mode R → ℕ) (n : ℕ)
    (hc : ∀ m, n < c m) (a b : Mode R → ℂ) :
    (∑ j : (∀ m, Fin (c m)), conj (occupationCoefficient a n (fun m => (j m).val)) *
      occupationCoefficient b n (fun m => (j m).val)) =
      (∑ m, conj (a m) * b m) ^ n := by
  let val (j : ∀ m, Fin (c m)) : Mode R → ℕ := fun m => (j m).val
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  calc
    _ = ∑ j ∈ Finset.univ.filter (fun j => ∑ m, val j m = n),
        conj (occupationCoefficient a n (val j)) * occupationCoefficient b n (val j) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : ∑ m, val j m = n <;> simp [hj, occupationCoefficient, val] at hj ⊢
    _ = _ := by
      refine Finset.sum_bij (fun j _ => val j) ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_piAntidiag.mpr
          ⟨(Finset.mem_filter.mp hj).2, fun _ _ => Finset.mem_univ _⟩
      · intro j₁ _ j₂ _ hj
        funext m
        exact Fin.ext (congrFun hj m)
      · intro j hj
        have hsum := (Finset.mem_piAntidiag.mp hj).1
        have hle (m : Mode R) : j m ≤ n := by
          rw [← hsum]
          exact Finset.single_le_sum (fun i _ => Nat.zero_le (j i)) (Finset.mem_univ m)
        let l (m : Mode R) : Fin (c m) := ⟨j m, (hle m).trans_lt (hc m)⟩
        exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum⟩, rfl⟩
      · intro j hj
        exact occupation_pair_term n a b (Finset.mem_filter.mp hj).2

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {L : Route t} {P : RecordTape.Tape}

/-- The normalized one-particle coefficients have squared norm one when
the measured span captures a positive weight. -/
theorem unitCoefficient_pair_self (D : Receiver t L P) (u : t.Port) (ρ : ℝ)
    (h : 0 < weight D u ρ) :
    (∑ m, conj (unitCoefficient D u ρ m) * unitCoefficient D u ρ m) = 1 := by
  have hterm (m : Mode R) :
      conj (unitCoefficient D u ρ m) * unitCoefficient D u ρ m =
        ((‖coefficient D u ρ m‖ ^ 2 : ℝ) : ℂ) / (weight D u ρ : ℂ) := by
    unfold unitCoefficient
    rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, complex_sqrt_mul_self h.le,
      Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  simp_rw [hterm]
  rw [← Finset.sum_div, ← Complex.ofReal_sum]
  exact div_self (Complex.ofReal_ne_zero.mpr h.ne')

/-- The occupation coefficients of a normalized guide have squared norm
one on the register with the actual digit caps. -/
theorem occupationCoefficient_unit_self (D : Receiver t L P) (u : t.Port) (ρ : ℝ)
    (h : 0 < weight D u ρ) (c : Mode R → ℕ) (n : ℕ) (hc : ∀ m, n < c m) :
    (∑ j : (∀ m, Fin (c m)),
      conj (occupationCoefficient (unitCoefficient D u ρ) n (fun m => (j m).val)) *
        occupationCoefficient (unitCoefficient D u ρ) n (fun m => (j m).val)) = 1 := by
  rw [occupationCoefficient_pair c n hc, unitCoefficient_pair_self D u ρ h, one_pow]

end QG.Scalar.Records
