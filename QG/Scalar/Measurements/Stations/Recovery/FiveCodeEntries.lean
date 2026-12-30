import QG.Scalar.Measurements.Stations.Recovery.FiveCodeBasis

/-! The two-erasure test on the literal five-qubit stabilizer code. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Measurements.Stations.FiveCodeEntries

open QG.ScalarModel QG.ScalarModel.Shares

set_option autoImplicit false

def erasureMatrix (E : Mask) (a b : Shares.String 5) : Op (Register (Shares.String 5)) :=
  ∑ i, ∑ j, if (∀ k ∈ E, i k = a k ∧ j k = b k) ∧ (∀ k ∉ E, i k = j k)
    then mu i j else 0

private def erasureReplace (E : Mask) (i b : Shares.String 5) : Shares.String 5 :=
  fun k => if k ∈ E then b k else i k

private theorem erasureMatrix_apply (E : Mask) (a b : Shares.String 5)
    (v : (Register (Shares.String 5)).E) (i : Shares.String 5) :
    erasureMatrix E a b v i = if ∀ k ∈ E, i k = a k then v (erasureReplace E i b) else 0 := by
  let K (i j : Shares.String 5) : ℂ :=
    if (∀ k ∈ E, i k = a k ∧ j k = b k) ∧ (∀ k ∉ E, i k = j k) then 1 else 0
  have hMat : erasureMatrix E a b = ∑ i, ∑ j, K i j • mu i j := by
    unfold erasureMatrix
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [K, ite_smul]
  rw [hMat, register_matrix_apply]
  by_cases ha : ∀ k ∈ E, i k = a k
  · rw [ite_eq_left ha, Finset.sum_eq_single (erasureReplace E i b)]
    · have hHere : (∀ k ∈ E, i k = a k ∧ erasureReplace E i b k = b k) ∧
          (∀ k ∉ E, i k = erasureReplace E i b k) :=
        ⟨fun k hk => ⟨ha k hk, by simp [erasureReplace, hk]⟩,
          fun k hk => by simp [erasureReplace, hk]⟩
      dsimp only [K]
      rw [ite_eq_left hHere, one_mul]
    · intro j _ hj
      have hOther : ¬((∀ k ∈ E, i k = a k ∧ j k = b k) ∧ (∀ k ∉ E, i k = j k)) := by
        rintro ⟨hLeft, hRight⟩
        apply hj
        funext k
        by_cases hk : k ∈ E
        · exact (hLeft k hk).2.trans (by simp [erasureReplace, hk])
        · exact (hRight k hk).symm.trans (by simp [erasureReplace, hk])
      simp [K, hOther]
    · simp
  · rw [ite_eq_right ha]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hOther : ¬((∀ k ∈ E, i k = a k ∧ j k = b k) ∧ (∀ k ∉ E, i k = j k)) :=
      fun h => ha (fun k hk => (h.1 k hk).1)
    simp [K, hOther]

private def pairLetters (j k : Fin 5) (u v : Bit) : Shares.String 5 :=
  fun l => if l = j then u else if l = k then v else 0

private theorem pair_erasureReplace (j k : Fin 5) (i b : Shares.String 5) :
    erasureReplace {j, k} i b = erasureReplace {j, k} i (pairLetters j k (b j) (b k)) := by
  funext l
  by_cases hj : l = j
  · subst l
    simp [erasureReplace, pairLetters]
  by_cases hk : l = k
  · subst l
    simp [erasureReplace, pairLetters, hj]
  · simp [erasureReplace, hj, hk]

private def pairOverlap (j k : Fin 5) (e₀ e₁ f₀ f₁ l r : Bit) : ℤ :=
  ∑ i : Shares.String 5,
    if i j = e₀ ∧ i k = e₁ then
      fiveCoefficient l i * fiveCoefficient r (erasureReplace {j,k} i (pairLetters j k f₀ f₁))
    else 0

set_option maxHeartbeats 1500000 in
/-- The unnormalized integer entries have four surviving diagonal terms.
This finite calculation includes all off-diagonal cancellations. -/
private theorem pairOverlap_eq : ∀ j k : Fin 5, j ≠ k → ∀ e₀ e₁ f₀ f₁ l r : Bit,
    pairOverlap j k e₀ e₁ f₀ f₁ l r = if (e₀ = f₀ ∧ e₁ = f₁) ∧ l = r then 4 else 0 := by
  decide +kernel

theorem erasure_inner_pair {j k : Fin 5} (hjk : j ≠ k) (a b : Shares.String 5) (l r : Bit) :
    ⟪fiveCodeword l, erasureMatrix {j,k} a b (fiveCodeword r)⟫_ℂ =
      if (a j = b j ∧ a k = b k) ∧ l = r then 1/4 else 0 := by
  have hOverlap : (pairOverlap j k (a j) (a k) (b j) (b k) l r : ℂ) =
      if (a j = b j ∧ a k = b k) ∧ l = r then 4 else 0 := by
    exact_mod_cast pairOverlap_eq j k hjk (a j) (a k) (b j) (b k) l r
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  calc
    _ = (pairOverlap j k (a j) (a k) (b j) (b k) l r : ℂ)/16 := by
      rw [pairOverlap, Int.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      change erasureMatrix {j,k} a b (fiveCodeword r) i * (starRingEnd ℂ) (fiveCodeword l i) = _
      have hMatch : (∀ x ∈ ({j,k} : Mask), i x = a x) ↔ (i j = a j ∧ i k = a k) := by simp
      rw [erasureMatrix_apply]
      by_cases h : i j = a j ∧ i k = a k
      · rw [ite_eq_left (hMatch.mpr h), ite_eq_left h, pair_erasureReplace,
          fiveCodeword_apply, fiveCodeword_apply, Int.cast_mul,
          map_div₀, map_ofNat, starRingEnd_apply, star_intCast]
        ring
      · rw [ite_eq_right (fun hm => h (hMatch.mp hm)), ite_eq_right h]
        norm_num
    _ = _ := by rw [hOverlap]; split <;> norm_num

end QG.Scalar.Measurements.Stations.FiveCodeEntries
