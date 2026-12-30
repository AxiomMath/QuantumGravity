import QG.Scalar.Scattering.Products.FieldProduct

/-! The lowest count coefficient of a product of vacuum-orthogonal factors. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition
open private config_total from QG.Boson.Removal.Extension

variable {H : Hilbert} (S : Sectors H)

private theorem fieldJoin_power_pair (r s k : ℕ) (u : realFrameSpace) (a b : H.E) :
    ⟪orderedPower S k u, fieldJoin S r s (orderedPure a b)⟫_ℂ =
      ∑ i ∈ Finset.range (r+1), ∑ j ∈ Finset.range (s+1),
        if i+j = k then ⟪orderedPower S i u, a⟫_ℂ * ⟪orderedPower S j u, b⟫_ℂ else 0 := by
  simp only [fieldJoin, sum_apply, inner_sum, ContinuousLinearMap.adjoint_inner_right]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i+j = k
  · subst k
    rw [orderedSplit_power, orderedPure_inner, ite_eq_left rfl]
  · rw [← orderedSplit_count S i j (orderedPower S k u), orderedPower, orderedCount_count,
      ite_eq_right hij, map_zero, inner_zero_left, ite_eq_right hij]

private theorem fieldProduct_leading_of_pos (r : ℕ) (hr : 0 < r) {n : ℕ}
    {v : Fin n → H.E} (hv : ∀ i, v i ∈ orderedLow S r)
    (h0 : ∀ i, ⟪S.vac, v i⟫_ℂ = 0) (A : Finset (Fin n)) (k : ℕ)
    (hk : k ≤ A.card) (u : realFrameSpace) :
    ⟪orderedPower S k u, fieldProduct S r v A⟫_ℂ =
      if k = A.card then ∏ i ∈ A, ⟪orderedPower S 1 u, v i⟫_ℂ else 0 := by
  induction A using Finset.induction_on generalizing k with
  | empty =>
    have h : k = 0 := Nat.eq_zero_of_le_zero (by simpa only [Finset.card_empty] using hk)
    subst k
    simp only [orderedPower_zero, fieldProduct_empty, S.vac_unit, Finset.card_empty,
      ite_true, Finset.prod_empty]
  | @insert a A ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hk ⊢
    rw [fieldProduct_insert S r hv ha, fieldJoin_power_pair, Finset.prod_insert ha]
    let P := ∏ b ∈ A, ⟪orderedPower S 1 u, v b⟫_ℂ
    let q := ⟪orderedPower S 1 u, v a⟫_ℂ
    have hTerm (i j : ℕ) :
        (if i+j = k then
          ⟪orderedPower S i u, fieldProduct S r v A⟫_ℂ * ⟪orderedPower S j u, v a⟫_ℂ
          else 0) =
        if i = A.card then if j = 1 then if k = A.card + 1 then P * q else 0 else 0 else 0 := by
      by_cases hs : i+j = k
      · rw [ite_eq_left hs]
        by_cases hj0 : j = 0
        · subst j
          simp [orderedPower_zero, h0]
        · have hi : i ≤ A.card := by omega
          rw [ih i hi]
          by_cases he : i = A.card
          · subst i
            have hj : j = 1 := by omega
            subst j
            simp [P, q, hs.symm]
          · simp [he]
      · rw [ite_eq_right hs]
        by_cases hi : i = A.card
        · by_cases hj : j = 1
          · have hk' : k ≠ A.card + 1 := by omega
            simp [hi, hj, hk']
          · simp [hj]
        · simp [hi]
    simp_rw [hTerm]
    have hr' : 1 ≤ r := hr
    have hFirst : A.card ∈ Finset.range (r*A.card+1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le
        (by simpa only [one_mul] using Nat.mul_le_mul_right A.card hr'))
    have hSecond : 1 ∈ Finset.range (r+1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single_of_mem A.card hFirst (fun i _ hi => by simp [hi])]
    rw [Finset.sum_eq_single_of_mem 1 hSecond (fun j _ hj => by simp [hj])]
    simp [P, q, mul_comm]

/-- Below the number of vacuum-orthogonal factors there is no coefficient.
At that count only the one-particle entry from every factor survives. -/
theorem fieldProduct_leading (r : ℕ) {n : ℕ} {v : Fin n → H.E}
    (hv : ∀ i, v i ∈ orderedLow S r) (h0 : ∀ i, ⟪S.vac, v i⟫_ℂ = 0)
    (A : Finset (Fin n)) (k : ℕ) (hk : k ≤ A.card) (u : realFrameSpace) :
    ⟪orderedPower S k u, fieldProduct S r v A⟫_ℂ =
      if k = A.card then ∏ i ∈ A, ⟪orderedPower S 1 u, v i⟫_ℂ else 0 := by
  have hv' (i : Fin n) : v i ∈ orderedLow S (r+1) :=
    orderedLow_mono S (Nat.le_succ r) (hv i)
  have he : fieldProduct S r v A = fieldProduct S (r+1) v A := by
    apply eqByTotal (config_total S)
    intro h
    rw [fieldProduct_pair S r hv A h, fieldProduct_pair S (r+1) hv' A h]
  rw [he]
  exact fieldProduct_leading_of_pos S (r+1) (Nat.zero_lt_succ r) hv' h0 A k hk u

end QG.Scalar.Scattering
