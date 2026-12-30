import QG.Scalar.Scattering.PhaseSpace.Kinematics

/-! Energy fractions and pair virtuality on the positive-mass five-point shell. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Canonical

theorem minkowski_comm (p q : Four) : minkowski p q = minkowski q p := by
  rw [minkowski, minkowski, real_inner_comm p.2 q.2]
  ring

theorem minkowski_sum_left {ι : Type*} (s : Finset ι) (p : ι → Four) (q : Four) :
    minkowski (∑ i ∈ s, p i) q = ∑ i ∈ s, minkowski (p i) q := by
  simp only [minkowski, Prod.fst_sum, Prod.snd_sum, sum_inner, Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib, Finset.sum_mul]

theorem minkowski_sum_right {ι : Type*} (s : Finset ι) (p : ι → Four) (q : Four) :
    minkowski q (∑ i ∈ s, p i) = ∑ i ∈ s, minkowski q (p i) := by
  rw [minkowski_comm q, minkowski_sum_left]
  exact Finset.sum_congr rfl (fun i _ => minkowski_comm (p i) q)

theorem minkowski_null_nonpos (p q : Space3) :
    minkowski (nullVec p) (nullVec q) ≤ 0 := by
  unfold minkowski nullVec
  linarith [real_inner_le_norm p q]

private theorem mass_sq (u : FiveShell) :
    mass u ^ 2 = -minkowski (total u.val.1) (total u.val.1) := by
  have hp : 0 < Real.sqrt (-minkowski (total u.val.1) (total u.val.1)) := mass_pos u
  exact Real.sq_sqrt (Real.sqrt_pos.mp hp).le

theorem rho_nonneg (u : FiveShell) (a : Fin 3) : 0 ≤ rho u a := by
  apply div_nonneg _ (sq_nonneg _)
  rw [u.property.1, total, minkowski_sum_left]
  exact neg_nonneg.mpr (Finset.sum_nonpos fun i _ => minkowski_null_nonpos _ _)

theorem rho_sum (u : FiveShell) : ∑ a, rho u a = 1 := by
  unfold rho
  rw [← Finset.sum_div, Finset.sum_neg_distrib, ← minkowski_sum_right]
  change -minkowski (total u.val.1) (total u.val.2) / mass u ^ 2 = 1
  rw [← u.property.1, ← mass_sq]
  exact div_self (pow_ne_zero 2 (mass_pos u).ne')

theorem rho_half (u : FiveShell) (a : Fin 3) : rho u a ≤ 1 / 2 := by
  let k : Fin 3 → Four := fun i => nullVec (u.val.2 i)
  let s : Finset (Fin 3) := Finset.univ.erase a
  have hsplit (v : Four) :
      minkowski (total u.val.2) v =
        (∑ i ∈ s, minkowski (k i) v) + minkowski (k a) v := by
    rw [total, minkowski_sum_left]
    exact (Finset.sum_erase_add Finset.univ (fun i => minkowski (k i) v)
      (Finset.mem_univ a)).symm
  have hnull : minkowski (k a) (k a) = 0 := by
    simp only [k, nullVec, minkowski, real_inner_self_eq_norm_sq]
    ring
  have hrow (i : Fin 3) : minkowski (k i) (total u.val.2) ≤ minkowski (k i) (k a) := by
    rw [minkowski_comm (k i) (total u.val.2), hsplit, minkowski_comm (k a) (k i)]
    exact add_le_of_nonpos_left (Finset.sum_nonpos fun j _ => minkowski_null_nonpos _ _)
  have hpair : minkowski (total u.val.2) (total u.val.2) ≤
      2 * minkowski (total u.val.2) (k a) := by
    calc
      minkowski (total u.val.2) (total u.val.2) =
          (∑ i ∈ s, minkowski (k i) (total u.val.2)) + minkowski (k a) (total u.val.2) :=
        hsplit _
      _ ≤ (∑ i ∈ s, minkowski (k i) (k a)) + minkowski (k a) (total u.val.2) :=
        add_le_add (Finset.sum_le_sum fun i _ => hrow i) le_rfl
      _ = 2 * minkowski (total u.val.2) (k a) := by
        rw [minkowski_comm (k a) (total u.val.2)]
        linarith [hsplit (k a), hnull]
  unfold rho
  rw [div_le_iff₀ (pow_pos (mass_pos u) 2), mass_sq, u.property.1]
  change -minkowski (total u.val.2) (k a) ≤
    1 / 2 * -minkowski (total u.val.2) (total u.val.2)
  linarith

theorem virtuality_le (u : FiveShell) (a b : Fin 3) (hab : a ≠ b) :
    virtuality u a b ≤ 2 * rho u a := by
  let p := u.val.2 a
  let q := u.val.2 b
  have hne : (Sum.inr a : PairIndex 2 3) ≠ Sum.inr b := fun h => hab (Sum.inr.inj h)
  have hpair : squareMass (signedLegs u.val.1 u.val.2) (outgoing a b) =
      2 * minkowski (nullVec p) (nullVec q) := by
    unfold squareMass outgoing
    rw [Finset.sum_pair hne]
    change minkowski (-nullVec p + -nullVec q) (-nullVec p + -nullVec q) =
      2 * minkowski (nullVec p) (nullVec q)
    simp only [minkowski, nullVec, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
      inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      real_inner_self_eq_norm_sq, real_inner_comm q p]
    ring
  have hbound : minkowski (total u.val.1) (nullVec p) ≤ minkowski (nullVec p) (nullVec q) := by
    rw [u.property.1, total, minkowski_sum_left]
    have h := Finset.single_le_sum
      (f := fun i => -minkowski (nullVec (u.val.2 i)) (nullVec p))
      (fun i _ => neg_nonneg.mpr (minkowski_null_nonpos (u.val.2 i) p))
      (Finset.mem_univ b)
    rw [Finset.sum_neg_distrib, neg_le_neg_iff] at h
    exact h.trans_eq (minkowski_comm _ _)
  rw [virtuality, hpair, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (minkowski_null_nonpos p q)), rho, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

end QG.Scalar.Scattering
