import QG.Oscillator.Jordan
import QG.Oscillator.Weights

/-! Positive radial powers at every occupation. Squaring the Jordan operators
in each canonical pair gives a recursion with three nonnegative terms. -/

noncomputable section
open MvPolynomial
namespace QG.Oscillator
open ScalarModel

variable {n : ℕ} {hbar : ℝ}

private theorem pair_square {A : Type} [Ring A] [Algebra ℂ A]
    (hh : 0 < hbar) (L R : A) :
    ((scale hbar : ℂ) • (L + R)) ^ 2 +
        (Complex.I • (scale hbar : ℂ) • (R - L)) ^ 2 =
      (hbar : ℂ) • (L * R + R * L) := by
  rw [smul_pow, smul_pow, smul_pow, Complex.I_sq, scale_sq hh]
  simp only [sq, add_mul, mul_add, sub_mul, mul_sub]
  module

theorem q_op (hh : 0 < hbar) (i : Fin n) :
    polyOp hbar (.inl i) = (scale hbar : ℂ) • (annihilate hbar i + create hbar i) :=
  LinearMap.ext (q_ladders hh i)

theorem p_op (hh : 0 < hbar) (i : Fin n) :
    polyOp hbar (.inr i) = Complex.I • (scale hbar : ℂ) • (create hbar i - annihilate hbar i) :=
  LinearMap.ext (p_ladders hh i)

theorem canonical_pair_square (hh : 0 < hbar) (i : Fin n) :
    polyOp hbar (.inl i) ^ 2 + polyOp hbar (.inr i) ^ 2 =
      (hbar : ℂ) • (annihilate hbar i * create hbar i + create hbar i * annihilate hbar i) := by
  rw [q_op hh, p_op hh, pair_square hh]

theorem jordan_pair_square (hh : 0 < hbar) (i : Fin n) :
    (jordan (polyOp hbar (.inl i))) ^ 2 + (jordan (polyOp hbar (.inr i))) ^ 2 =
      (hbar : ℂ) • (jordan (annihilate hbar i) * jordan (create hbar i) +
        jordan (create hbar i) * jordan (annihilate hbar i)) := by
  rw [q_op hh, p_op hh, map_smul, map_smul, map_smul, map_add, map_sub]
  exact pair_square (A := Module.End ℂ (CoreOp n)) hh
    (jordan (annihilate hbar i)) (jordan (create hbar i))

private theorem radial_succ (k : ℕ) :
    weyl hbar (radiusSq n ^ (k + 1)) =
      ∑ i : Fin n, ((jordan (polyOp hbar (.inl i))) ^ 2 +
        (jordan (polyOp hbar (.inr i))) ^ 2) (weyl hbar (radiusSq n ^ k)) := by
  have hp : ∀ p : PhasePoly n, weyl hbar (radiusSq n * p) =
      ∑ i : Fin n, ((jordan (polyOp hbar (.inl i))) ^ 2 +
        (jordan (polyOp hbar (.inr i))) ^ 2) (weyl hbar p) := by
    intro p
    rw [radiusSq, Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [add_mul, sq, mul_assoc, map_add, weyl_X_mul, LinearMap.add_apply,
      Module.End.mul_apply]
  rw [pow_succ', hp]

/-- Wall eigenvalue on any occupation of total number l. This form of the
recursion keeps the lower and upper estimates positive term by term. -/
def radialEigen (hbar : ℝ) (n : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k+1, l => hbar / 2 * ((2 * l + n) * radialEigen hbar n k l +
      (l + (n : ℝ)) * radialEigen hbar n k (l + 1) + l * radialEigen hbar n k (l - 1))

private theorem shifted_down (hh : 0 < hbar) (T : CoreOp n) (f : ℕ → ℝ)
    (ht : ∀ m, T (packet hbar m) = (f (level m) : ℂ) • packet hbar m)
    (i : Fin n) (m : Occupation n) :
    T (annihilate hbar i (packet hbar m)) =
      (f (level m - 1) : ℂ) • annihilate hbar i (packet hbar m) := by
  by_cases hi : m i = 0
  · simp [annihilate_packet_zero hh hi]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + step i :=
    ⟨_, (tsub_add_cancel_of_le (step_le (Nat.pos_of_ne_zero hi))).symm⟩
  rw [annihilate_packet_succ hh, level_add_step, Nat.add_sub_cancel, map_smul, ht, smul_comm]

private theorem jordan_on_packet (hh : 0 < hbar) (T : CoreOp n) (f : ℕ → ℝ)
    (ht : ∀ m, T (packet hbar m) = (f (level m) : ℂ) • packet hbar m)
    (i : Fin n) (m : Occupation n) :
    ((jordan (polyOp hbar (.inl i))) ^ 2 + (jordan (polyOp hbar (.inr i))) ^ 2)
        T (packet hbar m) =
      (↑(hbar / 2 * ((2 * (m i : ℝ) + 1) * f (level m) +
        (m i + 1 : ℝ) * f (level m + 1) + m i * f (level m - 1))) : ℂ) • packet hbar m := by
  have hC : T (create hbar i (packet hbar m)) =
      (f (level m + 1) : ℂ) • create hbar i (packet hbar m) := by
    rw [create_packet, ht, level_add_step]
  have hA := shifted_down hh T f ht i m
  have hAC : annihilate hbar i (create hbar i (packet hbar m)) =
      ((m i : ℂ) + 1) • packet hbar m := by
    rw [create_packet, annihilate_packet_succ hh]
  rw [jordan_pair_square hh]
  simp only [Module.End.mul_apply, jordan_apply, LinearMap.add_apply, LinearMap.smul_apply,
    ht, hC, hA, hAC, create_annihilate_packet hh, map_add, map_smul]
  push_cast
  module

theorem radial_packet (hh : 0 < hbar) (k : ℕ) (m : Occupation n) :
    weyl hbar (radiusSq n ^ k) (packet hbar m) =
      (radialEigen hbar n k (level m) : ℂ) • packet hbar m := by
  induction k generalizing m with
  | zero => simp [weyl_one, radialEigen]
  | succ k ih =>
    rw [radial_succ, LinearMap.sum_apply]
    simp_rw [jordan_on_packet hh _ _ ih]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum]
    congr 2
    rw [radialEigen, ← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, level, Nat.cast_sum]

theorem radial_weight {H : Hilbert} (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (k : ℕ) :
    weyl hbar (radiusSq n ^ k) = weight hh U (fun m => radialEigen hbar n k (level m)) := by
  apply (polyBasis hh U).ext
  intro m
  rw [polyBasis_apply, weight_unitPoly, unitPoly, map_smul, radial_packet hh, smul_comm]

@[simp] theorem radialEigen_one (hbar : ℝ) (n l : ℕ) :
    radialEigen hbar n 1 l = hbar * (2 * (l : ℝ) + n) := by
  simp only [radialEigen]
  ring

theorem radialEigen_nonneg (hh : 0 < hbar) (n k l : ℕ) : 0 ≤ radialEigen hbar n k l := by
  induction k generalizing l with
  | zero => simp [radialEigen]
  | succ k ih =>
    rw [radialEigen]
    have := ih l
    have := ih (l + 1)
    have := ih (l - 1)
    positivity

theorem radialEigen_lower (hh : 0 < hbar) (hn : 0 < n) (k l : ℕ) :
    (hbar / 2)^k * (1 + (l : ℝ))^k ≤ radialEigen hbar n k l := by
  induction k with
  | zero => simp [radialEigen]
  | succ k ih =>
    rw [radialEigen, pow_succ' (hbar / 2), pow_succ' (1 + (l : ℝ)), mul_assoc,
      mul_left_comm ((hbar / 2) ^ k)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hc : 1 + (l : ℝ) ≤ 2 * l + n := by
      linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn, Nat.cast_nonneg (α := ℝ) l]
    have h0 := radialEigen_nonneg hh n k l
    have h1 := radialEigen_nonneg hh n k (l + 1)
    have h2 := radialEigen_nonneg hh n k (l - 1)
    exact (mul_le_mul hc ih (by positivity) (by positivity)).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

theorem radialEigen_upper (hh : 0 < hbar) (n k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ l, radialEigen hbar n k l ≤ C * (1 + (l : ℝ)) ^ k := by
  induction k with
  | zero => exact ⟨1, one_pos, fun l => by simp [radialEigen]⟩
  | succ k ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨hbar / 2 * ((2 + n) * C + (1 + n) * (C * 2^k) + C), by positivity, fun l => ?_⟩
    have hc : (2 * (l : ℝ) + n) ≤ (2 + n) * (1 + (l : ℝ)) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) l)]
    have hc' : (l : ℝ) + n ≤ (1 + (n : ℝ)) * (1 + l) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) l)]
    have hd : 1 + ((l - 1 : ℕ) : ℝ) ≤ 1 + (l : ℝ) := by gcongr; omega
    have hu : 1 + ((l + 1 : ℕ) : ℝ) ≤ 2 * (1 + (l : ℝ)) := by push_cast; linarith
    have hn := radialEigen_nonneg hh n k
    rw [radialEigen]
    calc
      _ ≤ hbar / 2 * (((2 + n) * (1 + (l : ℝ))) * (C * (1 + (l : ℝ))^k) +
          ((1 + n) * (1 + (l : ℝ))) * (C * (2 * (1 + (l : ℝ)))^k) +
          (1 + (l : ℝ)) * (C * (1 + (l : ℝ))^k)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine add_le_add (add_le_add (mul_le_mul hc (h l) (hn _) (by positivity))
          (mul_le_mul hc' ((h (l+1)).trans ?_) (hn _) (by positivity)))
          (mul_le_mul (le_add_of_nonneg_left zero_le_one) ((h (l-1)).trans ?_) (hn _) (by positivity))
        · gcongr
        · gcongr
      _ = _ := by rw [mul_pow, pow_succ]; ring

theorem radiusSq_weyl_one :
    weyl hbar (radiusSq n) = ∑ i : Fin n,
      (polyOp hbar (.inl i) ^ 2 + polyOp hbar (.inr i) ^ 2) := by
  have h (v : Variable n) : weyl hbar (X v ^ 2) = polyOp hbar v ^ 2 := by
    rw [sq, weyl_X_mul, show weyl hbar (X v) = polyOp hbar v by
      have he := weyl_X_mul (hbar := hbar) v 1
      rw [mul_one, weyl_one, jordan_apply, mul_one, one_mul, ← two_smul ℂ,
        inv_smul_smul₀ (by norm_num)] at he
      exact he]
    rw [jordan_apply, ← two_smul ℂ, inv_smul_smul₀ (by norm_num), sq]
  rw [radiusSq, map_sum]
  simp only [h, Fintype.sum_sum_type, Finset.sum_add_distrib]

end QG.Oscillator
