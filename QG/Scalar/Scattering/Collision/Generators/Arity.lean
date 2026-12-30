import QG.Scalar.Scattering.Collision.Generators.Ordinary
import QG.Scalar.Scattering.PhaseSpace.Fractions

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel

private theorem outgoing_pair_value {r s : ℕ} (p : Shell r) (q : Shell s)
    (a b : Fin s) (hab : a ≠ b) :
    |squareMass (signedLegs p q) {(Sum.inr a : PairIndex r s), Sum.inr b}| =
      -2 * minkowski (nullVec (q a)) (nullVec (q b)) := by
  have hne : (Sum.inr a : PairIndex r s) ≠ Sum.inr b := fun h => hab (Sum.inr.inj h)
  have hpair :
      squareMass (signedLegs p q) {(Sum.inr a : PairIndex r s), Sum.inr b} =
        2 * minkowski (nullVec (q a)) (nullVec (q b)) := by
    rw [squareMass, Finset.sum_pair hne]
    change minkowski (-nullVec (q a) + -nullVec (q b)) (-nullVec (q a) + -nullVec (q b)) = _
    simp only [minkowski, nullVec, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
      inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      real_inner_self_eq_norm_sq, real_inner_comm (q b) (q a)]
    ring
  rw [hpair, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (minkowski_null_nonpos (q a) (q b))), neg_mul]

/-- Summing absolute squared masses over ordered distinct outgoing pairs
counts each two-leg block twice. -/
theorem outgoing_pair_sum {r s : ℕ} (p : Shell r) (q : Shell s) (hconserve : total p = total q) :
    (∑ a : Fin s, ∑ b ∈ Finset.univ.erase a,
      |squareMass (signedLegs p q) {(Sum.inr a : PairIndex r s), Sum.inr b}|) =
        2 * invariantMass (total p) ^ 2 := by
  have hrow (a : Fin s) :
      (∑ b ∈ Finset.univ.erase a, |squareMass (signedLegs p q)
        {(Sum.inr a : PairIndex r s), Sum.inr b}|) =
          -2 * minkowski (nullVec (q a)) (total q) := by
    have hdiag : minkowski (nullVec (q a)) (nullVec (q a)) = 0 := by
      simp only [minkowski, nullVec, real_inner_self_eq_norm_sq]
      ring
    have hsum := Finset.sum_erase_add Finset.univ (fun b => minkowski (nullVec (q a)) (nullVec (q b)))
      (Finset.mem_univ a)
    rw [hdiag, add_zero] at hsum
    calc
      _ = ∑ b ∈ Finset.univ.erase a, -2 * minkowski (nullVec (q a)) (nullVec (q b)) :=
        Finset.sum_congr rfl fun b hb => outgoing_pair_value p q a b (Finset.mem_erase.mp hb).1.symm
      _ = -2 * minkowski (nullVec (q a)) (total q) := by
        rw [← Finset.mul_sum, hsum, total, minkowski_sum_right]
  have htotal : minkowski (total q) (total q) ≤ 0 := by
    rw [total, minkowski_sum_left]
    exact Finset.sum_nonpos fun a _ => by
      rw [minkowski_sum_right]
      exact Finset.sum_nonpos fun b _ => minkowski_null_nonpos (q a) (q b)
  calc
    _ = ∑ a : Fin s, -2 * minkowski (nullVec (q a)) (total q) :=
      Finset.sum_congr rfl fun a _ => hrow a
    _ = -2 * minkowski (total q) (total q) := by
      rw [← Finset.mul_sum, ← minkowski_sum_left]
      rfl
    _ = 2 * invariantMass (total p) ^ 2 := by
      rw [hconserve, invariantMass, Real.sq_sqrt (neg_nonneg.mpr htotal)]
      ring

private theorem outgoing_pair_internal {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (a b : Fin s) (hab : a ≠ b) :
    {(Sum.inr a : PairIndex r s), Sum.inr b} ∈ internal (PairIndex r s) := by
  have hne : (Sum.inr a : PairIndex r s) ≠ Sum.inr b := fun h => hab (Sum.inr.inj h)
  simp only [internal, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
    Finset.card_pair hne, PairIndex, Fintype.card_sum, Fintype.card_fin]
  omega

/-- Summing the ordinary cutoff inequalities over ordered distinct outgoing
pairs bounds their number by twice the logarithmic cutoff factor. -/
theorem ordinary_count {r s : ℕ} (A : CollisionData) (c : Constants)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (p : Shell r) (q : Shell s)
    (hconserve : total p = total q) (h : ordinaryWindow A c p q ≠ 0) :
    (s : ℝ) * ((s : ℝ) - 1) < 2 * (1 + Real.log (1 / (c.vertex * invariantMass (total p)))) := by
  let m := invariantMass (total p)
  let L := 1 + Real.log (1 / (c.vertex * m))
  let v (a b : Fin s) := |squareMass (signedLegs p q) {(Sum.inr a : PairIndex r s), Sum.inr b}|
  have hrow (a : Fin s) : (Finset.univ.erase a).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    omega)
  have hnonempty : (Finset.univ : Finset (Fin s)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hstrict : (∑ a : Fin s, ∑ _b ∈ Finset.univ.erase a, (1 : ℝ)) <
      ∑ a : Fin s, ∑ b ∈ Finset.univ.erase a, L * v a b / m ^ 2 :=
    Finset.sum_lt_sum_of_nonempty hnonempty fun a _ =>
      Finset.sum_lt_sum_of_nonempty (hrow a) fun b hb =>
        ordinary_cut A c p q h _ (outgoing_pair_internal hr hs a b (Finset.mem_erase.mp hb).1.symm)
  have hm : m ≠ 0 := by
    intro hm
    simp only [hm, zero_pow (by decide : 2 ≠ 0), div_zero, Finset.sum_const_zero] at hstrict
    exact (not_lt_of_ge (Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => (zero_le_one : (0 : ℝ) ≤ 1))) hstrict
  have hnormalized : (∑ a : Fin s, ∑ b ∈ Finset.univ.erase a, L * v a b / m ^ 2) = 2 * L := by
    simp only [← Finset.sum_div, ← Finset.mul_sum]
    change L * (∑ a : Fin s, ∑ b ∈ Finset.univ.erase a, |squareMass (signedLegs p q)
      {(Sum.inr a : PairIndex r s), Sum.inr b}|) / m ^ 2 = 2 * L
    rw [outgoing_pair_sum p q hconserve]
    change L * (2 * m ^ 2) / m ^ 2 = 2 * L
    rw [← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero 2 hm), mul_comm]
  have hcard (a : Fin s) : (∑ _b ∈ Finset.univ.erase a, (1 : ℝ)) = (s : ℝ) - 1 := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.cast_card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  rw [hnormalized] at hstrict
  simpa only [hcard, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] using hstrict

/-- A positive lower mass bound gives a uniform finite bound on the
outgoing arity of every nonzero ordinary window. -/
theorem ordinary_count_uniform {r s : ℕ} (A : CollisionData) (c : Constants)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (p : Shell r) (q : Shell s)
    (hconserve : total p = total q) (h : ordinaryWindow A c p q ≠ 0)
    (m₀ : ℝ) (hm₀ : 0 < m₀) (hm : m₀ ≤ invariantMass (total p)) :
    s < ⌈2 * (1 + Real.log (1 / (c.vertex * m₀)))⌉₊ := by
  have hcount := ordinary_count A c hr hs p q hconserve h
  have hz := mul_pos (vertex_pos c) hm₀
  have hzle := mul_le_mul_of_nonneg_left hm (vertex_pos c).le
  have hlog := Real.log_le_log (one_div_pos.mpr (hz.trans_le hzle)) (one_div_le_one_div_of_le hz hzle)
  have hs' : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hself : (s : ℝ) ≤ (s : ℝ) * ((s : ℝ) - 1) := calc
    (s : ℝ) = (s : ℝ) * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  exact Nat.lt_ceil.mpr (by linarith)

end QG.Scalar.Scattering
