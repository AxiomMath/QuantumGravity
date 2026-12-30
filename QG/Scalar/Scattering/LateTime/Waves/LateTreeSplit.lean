import QG.Scalar.Scattering.LateTime.Waves.LateTreeProfile

/-! Propagation of pointwise support and regularity through an ordered split. -/

noncomputable section

open Set

namespace QG.Scalar.Scattering
open ScalarModel Boson

private theorem lateTreeSplit_incident_lip {m : ℕ} (k l : Shell (m+2)) :
    ‖fastTreeIncident k - fastTreeIncident l‖ ≤ 2 * ‖k - l‖ := by
  apply (pi_norm_le_iff_of_nonempty _).mpr
  intro j
  induction j using Fin.cases with
  | zero =>
    change ‖(k 0 + k 1) - (l 0 + l 1)‖ ≤ _
    rw [show (k 0 + k 1) - (l 0 + l 1) = (k 0 - l 0) + (k 1 - l 1) by abel, two_mul]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_le_pi_norm (k - l) 0) (norm_le_pi_norm (k - l) 1))
  | succ j =>
    change ‖(k - l) j.succ.succ‖ ≤ _
    exact (norm_le_pi_norm (k - l) _).trans
      (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))

theorem late_tree_split :
    ∃ C ≥ (0 : ℝ), ∀ {m : ℕ} {K : FastTreeKernel} {δ B D : ℝ},
      δ ∈ Ioc (0 : ℝ) 1 → 0 ≤ B → 0 ≤ D → LateTreeRow K δ B →
      ∀ {u : Sector (m+1)}, LateTreeBox u δ D →
        LateTreeBox (fastTreeSplit K u) (δ^2/16) (C*B*D) ∧
        (LateTreeProfile u δ D → LateTreeProfile (fastTreeSplit K u) (δ^2/16) (C*B*D)) ∧
        ∀ k i, fastTreeSplit K u k i ≠ 0 → ∃ j, u (fastTreeIncident k) j ≠ 0 := by
  classical
  let N := (Fintype.card Component : ℝ)
  have hN : 0 ≤ N := by positivity
  refine ⟨3*N, by positivity, ?_⟩
  intro m K δ B D hδ hB hD hK u hu
  let A (k : Shell (m+2)) (i : Spins (m+2)) (d : Component) := K (i 0) (i 1) d (k 0,k 1)
  let v (k : Shell (m+2)) (i : Spins (m+2)) (d : Component) :=
    u (fastTreeIncident k) (Fin.cons d (Fin.tail (Fin.tail i)))
  have hHard (k : Shell (m+2)) (i : Spins (m+2)) (d : Component) (hv : v k i d ≠ 0) :
      δ ≤ ‖planeTriple (k 0,k 1)‖ := by
    have h := (hu.support _ _ hv 0).1
    change δ ≤ ‖k 0 + k 1‖ at h
    have h' := norm_le_pi_norm (planeTriple (k 0,k 1)) (2 : Fin 3)
    change ‖-k 0 - k 1‖ ≤ _ at h'
    rw [← neg_add', norm_neg] at h'
    exact h.trans h'
  have hSize (k : Shell (m+2)) (i : Spins (m+2)) (d : Component) :
      ‖A k i d * v k i d‖ ≤ B*D := by
    by_cases hv : v k i d = 0
    · simpa only [hv, mul_zero, norm_zero] using mul_nonneg hB hD
    rw [norm_mul]
    exact mul_le_mul (hK.size _ _ _ _ (hHard k i d hv)) (hu.size _ _) (norm_nonneg _) hB
  have hWitness (k : Shell (m+2)) (i : Spins (m+2)) (ht : fastTreeSplit K u k i ≠ 0) :
      ∃ d, A k i d ≠ 0 ∧ v k i d ≠ 0 := by
    obtain ⟨d, _, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show (∑ d, A k i d * v k i d) ≠ 0 from ht)
    exact ⟨d, left_ne_zero_of_mul hd, right_ne_zero_of_mul hd⟩
  have hSmall : δ^2/16 ≤ δ := by
    have hSq := mul_le_mul_of_nonneg_left hδ.2 hδ.1.le
    nlinarith only [hSq, hδ.1.le]
  have hBox : LateTreeBox (fastTreeSplit K u) (δ^2/16) (3*N*B*D) := by
    constructor
    · intro k i
      change ‖∑ d, A k i d * v k i d‖ ≤ _
      calc
        _ ≤ ∑ _d : Component, B*D := norm_sum_le_of_le _ (fun d _ => hSize k i d)
        _ = N * (B*D) := by simp [N, nsmul_eq_mul]
        _ ≤ _ := by nlinarith only [mul_nonneg hN (mul_nonneg hB hD)]
    · intro k i ht j
      obtain ⟨d, hd, hv⟩ := hWitness k i ht
      have hPlane := hK.support _ _ _ _ (hHard k i d hv) hd
      induction j using Fin.cases with
      | zero => exact hPlane 0
      | succ j =>
        induction j using Fin.cases with
        | zero => exact hPlane 1
        | succ j =>
          have h := hu.support _ _ hv j.succ
          change ‖k j.succ.succ‖ ∈ Icc δ 1 at h
          exact ⟨hSmall.trans h.1, h.2⟩
  refine ⟨hBox, ?_, ?_⟩
  · intro hProfile
    refine ⟨hBox, ?_⟩
    intro k l i
    have hPair : ‖((k 0,k 1) : Space3 × Space3) - (l 0,l 1)‖ ≤ ‖k - l‖ := by
      rw [Prod.norm_def]
      exact max_le (norm_le_pi_norm (k - l) 0) (norm_le_pi_norm (k - l) 1)
    have hVLip (d : Component) : ‖v k i d - v l i d‖ ≤ D * (2 * ‖k - l‖) :=
      (hProfile.lip _ _ _).trans (mul_le_mul_of_nonneg_left (lateTreeSplit_incident_lip k l) hD)
    have hTerm (d : Component) :
        ‖A k i d * v k i d - A l i d * v l i d‖ ≤ 3 * B * D * ‖k - l‖ := by
      by_cases hk : v k i d = 0 <;> by_cases hl : v l i d = 0
      · simp only [hk, hl, mul_zero, sub_self, norm_zero]
        positivity
      · have hAL := hK.size (i 0) (i 1) d (l 0,l 1) (hHard l i d hl)
        calc
          _ = ‖A l i d‖ * ‖v k i d - v l i d‖ := by simp [hk]
          _ ≤ B * (D * (2 * ‖k - l‖)) := mul_le_mul hAL (hVLip d) (norm_nonneg _) hB
          _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hB hD) (norm_nonneg (k - l))]
      · have hAK := hK.size (i 0) (i 1) d (k 0,k 1) (hHard k i d hk)
        calc
          _ = ‖A k i d‖ * ‖v k i d - v l i d‖ := by simp [hl]
          _ ≤ B * (D * (2 * ‖k - l‖)) := mul_le_mul hAK (hVLip d) (norm_nonneg _) hB
          _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hB hD) (norm_nonneg (k - l))]
      · have hAK := hK.size (i 0) (i 1) d (k 0,k 1) (hHard k i d hk)
        have hALip : ‖A k i d - A l i d‖ ≤ B * ‖k - l‖ :=
          (hK.lip _ _ _ _ _ (hHard k i d hk) (hHard l i d hl)).trans
            (mul_le_mul_of_nonneg_left hPair hB)
        calc
          _ = ‖A k i d * (v k i d - v l i d) + (A k i d - A l i d) * v l i d‖ := by
            congr 1
            ring
          _ ≤ ‖A k i d‖ * ‖v k i d - v l i d‖ + ‖A k i d - A l i d‖ * ‖v l i d‖ := by
            simpa only [norm_mul] using norm_add_le
              (A k i d * (v k i d - v l i d)) ((A k i d - A l i d) * v l i d)
          _ ≤ B * (D * (2 * ‖k - l‖)) + (B * ‖k - l‖) * D :=
            add_le_add (mul_le_mul hAK (hVLip d) (norm_nonneg _) hB)
              (mul_le_mul hALip (hu.size _ _) (norm_nonneg _) (by positivity))
          _ = _ := by ring
    change ‖(∑ d, A k i d * v k i d) - ∑ d, A l i d * v l i d‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _d : Component, 3 * B * D * ‖k - l‖ := norm_sum_le_of_le _ (fun d _ => hTerm d)
      _ = _ := by simp only [N, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · intro k i ht
    obtain ⟨d, _, hv⟩ := hWitness k i ht
    exact ⟨Fin.cons d (Fin.tail (Fin.tail i)), hv⟩

end QG.Scalar.Scattering
