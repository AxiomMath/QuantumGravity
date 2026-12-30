import QG.Scalar.Scattering.Products.OrderedRecover

/-! The free subset recursion and its coherent product formula. -/

noncomputable section

open Finset
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson

private theorem recover_power_pair {H : Hilbert} (S : Sectors H) (N k : ℕ)
    (h : realFrameSpace) (t : OrderedTensor H.E H.E) :
    ⟪orderedPower S k h, orderedRecover S N t⟫_ℂ =
      ∑ j ∈ range (N+1), if k = j+1 then
        (((j+1 : ℕ) : ℂ)⁻¹) * ⟪orderedPure (orderedPower S 1 h) (orderedPower S j h), t⟫_ℂ
      else 0 := by
  rw [orderedRecover, _root_.sum_apply, inner_sum]
  apply sum_congr rfl
  intro j _
  rw [smul_apply, inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
  split
  · next hj => rw [hj, Nat.add_comm j 1, orderedSplit_power]
  · next hj =>
    rw [← orderedSplit_count S 1 j (orderedPower S k h)]
    change _ * ⟪orderedSplit S 1 j
      (orderedCount S (1+j) (orderedCount S k (S.expVec (configuration h)))), t⟫_ℂ = 0
    rw [orderedCount_count, ite_eq_right (by omega : 1+j ≠ k), map_zero, inner_zero_left, mul_zero]

/-- The vacuum-based singleton recurrence has the free product of one-leg
coherent pairings on every subset inside the occupation cutoff. -/
theorem exists_orderedFree {H : Hilbert} (S : Sectors H) (N : ℕ) {n : ℕ}
    (u : Fin n → H.E) :
    ∃ b : Finset (Fin n) → H.E, b ∅ = S.vac ∧
      (∀ A, A ≠ ∅ → b A = orderedRecover S N
        (∑ i ∈ A, orderedPure (u i) (b (A.erase i)))) ∧
      ∀ A, A.card ≤ N → ∀ h : realFrameSpace,
        ⟪S.expVec (configuration h), b A⟫_ℂ = ∏ i ∈ A, ⟪orderedPower S 1 h, u i⟫_ℂ := by
  let step (A : Finset (Fin n)) (prev : ∀ U ⊂ A, H.E) : H.E :=
    if A = ∅ then S.vac else orderedRecover S N (∑ i ∈ A.attach,
      orderedPure (u i.val) (prev (A.erase i.val) (erase_ssubset i.property)))
  let b := Finset.strongInduction step
  have hEmpty : b ∅ = S.vac := by
    change Finset.strongInduction step ∅ = _
    rw [Finset.strongInduction_eq]
    simp [step]
  have hRec (A : Finset (Fin n)) (hA : A ≠ ∅) :
      b A = orderedRecover S N (∑ i ∈ A, orderedPure (u i) (b (A.erase i))) := by
    change Finset.strongInduction step A = _
    rw [Finset.strongInduction_eq]
    simp only [step, ite_eq_right hA]
    exact congrArg (orderedRecover S N)
      (sum_attach A fun i => orderedPure (u i) (b (A.erase i)))
  have hPair (A : Finset (Fin n)) (k : ℕ) (h : realFrameSpace) :
      ⟪orderedPower S k h, b A⟫_ℂ = if k = A.card ∧ A.card ≤ N+1 then
        ∏ i ∈ A, ⟪orderedPower S 1 h, u i⟫_ℂ else 0 := by
    induction A using Finset.strongInductionOn generalizing k with
    | _ A ih =>
      by_cases he : A = ∅
      · subst A
        simp only [hEmpty, card_empty, Nat.zero_le, and_true, prod_empty]
        split
        · next hk => rw [hk, orderedPower_zero, S.vac_unit]
        · next hk =>
          rw [← orderedPower_zero S h]
          exact orderedPower_orthogonal S hk h h
      · let p (i : Fin n) : ℂ := ⟪orderedPower S 1 h, u i⟫_ℂ
        have hPos : 0 < A.card := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
        have hTensor (j : ℕ) (hj : j ∈ range (N+1)) :
            ⟪orderedPure (orderedPower S 1 h) (orderedPower S j h),
              ∑ i ∈ A, orderedPure (u i) (b (A.erase i))⟫_ℂ =
              (A.card : ℂ) * (if j+1 = A.card then ∏ i ∈ A, p i else 0) := by
          rw [inner_sum]
          calc
            _ = ∑ i ∈ A, if j+1 = A.card then ∏ i ∈ A, p i else 0 := by
              apply sum_congr rfl
              intro i hi
              have hjN := mem_range.mp hj
              have hCard : (j = (A.erase i).card ∧ (A.erase i).card ≤ N+1) ↔
                  j+1 = A.card := by rw [card_erase_of_mem hi]; omega
              rw [orderedPure_inner, ih (A.erase i) (erase_ssubset hi) j]
              simp only [hCard]
              split
              · exact mul_prod_erase A p hi
              · exact mul_zero _
            _ = _ := by rw [sum_const, nsmul_eq_mul]
        rw [hRec A he, recover_power_pair]
        by_cases hk : k = A.card ∧ A.card ≤ N+1
        · rw [ite_eq_left hk]
          have hs : A.card - 1 + 1 = A.card := by omega
          have hj : A.card - 1 ∈ range (N+1) := mem_range.mpr (by omega)
          rw [sum_eq_single_of_mem _ hj]
          · rw [ite_eq_left (hk.1.trans hs.symm), hTensor _ hj, ite_eq_left hs, hs, ← mul_assoc,
              inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hPos.ne'), one_mul]
          · intro j _ hj'
            rw [ite_eq_right (by omega : k ≠ j+1)]
        · rw [ite_eq_right hk]
          apply sum_eq_zero
          intro j hj
          have hjN := mem_range.mp hj
          by_cases hkj : k = j+1
          · rw [ite_eq_left hkj, hTensor _ hj, ite_eq_right (by omega : j+1 ≠ A.card), mul_zero, mul_zero]
          · rw [ite_eq_right hkj]
  refine ⟨b, hEmpty, hRec, ?_⟩
  intro A hA h
  have hSum : HasSum (fun k => ⟪orderedPower S k h, b A⟫_ℂ)
      ⟪S.expVec (configuration h), b A⟫_ℂ := by
    simpa only [Complex.ofReal_one, one_pow, one_smul, innerSLFlip_apply_apply] using
      (orderedPower_sum S 1 h).mapL (innerSLFlip ℂ (b A))
  have hSingle := hasSum_single (f := fun k => ⟪orderedPower S k h, b A⟫_ℂ) A.card
    (fun k hk => by rw [hPair A k h, ite_eq_right (fun he => hk he.1)])
  exact (hSum.unique hSingle).trans (by rw [hPair A A.card h, ite_eq_left ⟨rfl, by omega⟩])

end QG.Scalar.Scattering
