import QG.Scalar.Scattering.Reserves.ReserveLargeShapes
import QG.Scalar.Scattering.Reserves.ReserveRestPositive

/-! A one-parameter family of transverse seeds with a unique largest rest leg. -/

noncomputable section
open Set
open scoped Classical BigOperators InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay

open private reserve_transverse_unit from QG.Scalar.Scattering.Reserves.ReserveLargeSeed

/-- Vary the length of the unique largest leg throughout `(29/100,31/100)`.
The other hard leg on that side carries the balance. The seed remains
transverse and satisfies the same small-leg bounds for every length. -/
theorem reserve_axial_seed_lengths {M : UpperMesh} (C : Blocks M)
    (j m : ℕ) (P : Space3) {t : ℝ} (ht : t ∈ Ioo (29/100 : ℝ) (31/100)) :
    ∃ q ∈ unitShapes (m+4), (∀ i, ⟪P, q i⟫_ℝ = 0) ∧
      (∃ i, ‖q i‖ = t ∧ ∀ k ≠ i, ‖q k‖ < t) ∧
      ∃ I : Finset (Fin (m+4)), I.card = m ∧
        (∀ i ∈ I, M.edge (j+1) * ‖q i‖ <
          min ((C.d j)^(-4 : ℤ)) (((1+M.edge (j+1))^(-64 : ℤ))/4)) ∧
        ((∑ i ∈ I, ‖q i‖) < 1/100) ∧
        ∀ i ∉ I, ‖q i‖ ∈ Ioo (1/8 : ℝ) (3/8) := by
  have hex : ∃ e : Space3, ‖e‖ = 1 ∧ ⟪P,e⟫_ℝ = 0 := by
    by_cases hP : P = 0
    · obtain ⟨e,he⟩ := exists_norm_eq (E := Space3) (show (0 : ℝ) ≤ 1 by norm_num)
      exact ⟨e,he,by simp [hP]⟩
    · exact reserve_transverse_unit hP
  obtain ⟨e, he, heP⟩ := hex
  let u := M.edge (j+1)
  let b := min ((C.d j)^(-4 : ℤ)) (((1+u)^(-64 : ℤ))/4)
  have hu : 0 < u := (M.first ▸ M.low).trans_le (M.ordered.monotone (Nat.zero_le _))
  have hd : 0 < C.d j := by unfold Blocks.d coarseEdge; positivity
  have hb : 0 < b := lt_min (zpow_pos hd _) (by positivity)
  obtain ⟨ε, hε, hsmall⟩ := exists_between (show 0 < min (1 / (100 * ((m : ℝ)+1))) (b/u) by positivity)
  have hsmall₁ := hsmall.trans_le (min_le_left _ _)
  have hsmall₂ : u * ε < b := by
    rw [mul_comm]
    exact (lt_div_iff₀ hu).mp (hsmall.trans_le (min_le_right _ _))
  let s := (m : ℝ) * ε
  have hs : s < 1 / 100 := by
    have hh := (lt_div_iff₀ (show 0 < 100 * ((m : ℝ)+1) by positivity)).mp hsmall₁
    nlinarith [hε]
  have hs₀ : 0 ≤ s := mul_nonneg (Nat.cast_nonneg _) hε.le
  let a := 1/4 - s/2
  have ha : 0 < a := by dsimp [a]; linarith
  have ht₀ : 0 < t := (by norm_num : (0 : ℝ) < 29/100).trans ht.1
  have hb₀ : 0 < 1/2 - t := by linarith [ht.2]
  let hard : Fin 4 → ℝ := ![a, -t, a, -(1/2-t)]
  let w : Fin m ⊕ Fin 4 → ℝ := Sum.elim (fun _ => ε) hard
  let q (i : Fin (m+4)) : Space3 := w (finSumFinEquiv.symm i) • e
  let f : Fin m ↪ Fin (m+4) := (Function.Embedding.inl).trans finSumFinEquiv.toEmbedding
  let I := Finset.univ.map f
  have hI : I.card = m := by simp [I]
  have hqval (i : Fin m ⊕ Fin 4) : q (finSumFinEquiv i) = w i • e := by simp [q]
  have hnorm (i : Fin m ⊕ Fin 4) : ‖q (finSumFinEquiv i)‖ = |w i| := by
    rw [hqval, norm_smul, he, mul_one, Real.norm_eq_abs]
  have hthin (i : Fin m) : ‖q (f i)‖ = ε := by
    change ‖q (finSumFinEquiv (.inl i))‖ = ε
    rw [hnorm]
    exact abs_of_pos hε
  have hhard (i : Fin 4) : |hard i| ∈ Ioo (1/8 : ℝ) (3/8) := by
    have ha' : a ∈ Ioo (1/8 : ℝ) (3/8) := by
      change 1/8 < a ∧ a < 3/8
      dsimp [a]
      constructor <;> linarith
    have ht' : t ∈ Ioo (1/8 : ℝ) (3/8) := by constructor <;> linarith [ht.1, ht.2]
    have hb' : 1/2 - t ∈ Ioo (1/8 : ℝ) (3/8) := by constructor <;> linarith [ht.1, ht.2]
    fin_cases i
    · change |a| ∈ _
      rwa [abs_of_pos ha]
    · change |-t| ∈ _
      rwa [abs_neg, abs_of_pos ht₀]
    · change |a| ∈ _
      rwa [abs_of_pos ha]
    · change |-(1/2 - t)| ∈ _
      rwa [abs_neg, abs_of_pos hb₀]
  have hnonzero (i : Fin (m+4)) : q i ≠ 0 := by
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    apply norm_pos_iff.mp
    rw [hnorm]
    cases i with
    | inl i => exact abs_pos.mpr hε.ne'
    | inr i => exact (by norm_num : (0 : ℝ) < 1/8).trans (hhard i).1
  have htotal : total q = (1,0) := by
    have hsum (g : Fin (m+4) → ℝ) :
        (∑ i, g i) = ∑ i : Fin m ⊕ Fin 4, g (finSumFinEquiv i) :=
      (Fintype.sum_equiv finSumFinEquiv (fun i => g (finSumFinEquiv i)) g (fun _ => rfl)).symm
    apply Prod.ext
    · rw [total, Prod.fst_sum]
      change (∑ i, ‖q i‖) = 1
      rw [hsum, Fintype.sum_sum_type]
      simp only [hnorm, w, Sum.elim_inl, Sum.elim_inr, abs_of_pos hε, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Fin.sum_univ_four]
      change (m : ℝ) * ε + (|a| + |-t| + |a| + |-(1/2-t)|) = 1
      simp only [abs_neg, abs_of_pos ha, abs_of_pos ht₀, abs_of_pos hb₀]
      dsimp [a,s]
      ring
    · rw [total, Prod.snd_sum]
      change (∑ i, q i) = 0
      have hsmul : (∑ i, q i) = (∑ i : Fin (m+4), w (finSumFinEquiv.symm i)) • e := by
        rw [Finset.sum_smul]
      rw [hsmul, hsum, Fintype.sum_sum_type]
      simp only [Equiv.symm_apply_apply, w, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Fin.sum_univ_four]
      have hz : (m : ℝ) * ε + (hard 0 + hard 1 + hard 2 + hard 3) = 0 := by
        simp [hard, a, s]
        ring
      rw [hz, zero_smul]
  refine ⟨q, ⟨hnonzero, htotal⟩, (fun i => ?_), ?_, I, hI, (fun i hi => ?_), ?_,
    (fun i hi => ?_)⟩
  · change ⟪P, w (finSumFinEquiv.symm i) • e⟫_ℝ = 0
    rw [real_inner_smul_right, heP, mul_zero]
  · let imax : Fin (m+4) := finSumFinEquiv (.inr (1 : Fin 4))
    refine ⟨imax, ?_, ?_⟩
    · change ‖q (finSumFinEquiv (.inr (1 : Fin 4)))‖ = t
      rw [hnorm]
      simp [w, hard, abs_of_pos ht₀]
    · intro k hk
      obtain ⟨k,rfl⟩ := finSumFinEquiv.surjective k
      rw [hnorm]
      cases k with
      | inl k =>
        have hε' : ε ≤ 1/100 := by
          exact hsmall₁.le.trans (div_le_div_of_nonneg_left (by norm_num)
            (by norm_num : (0 : ℝ) < 100) (by nlinarith [Nat.cast_nonneg (α := ℝ) m]))
        simp only [w, Sum.elim_inl, abs_of_pos hε]
        linarith [ht.1]
      | inr k =>
        have hk' : k ≠ 1 := fun h => hk (by rw [h])
        fin_cases k
        · simp only [w, Sum.elim_inr]
          simp [hard, abs_of_pos ha]
          dsimp [a]
          linarith [ht.1]
        · exact (hk' rfl).elim
        · simp only [w, Sum.elim_inr]
          simp [hard, abs_of_pos ha]
          dsimp [a]
          linarith [ht.1]
        · change |-(1/2-t)| < t
          rw [abs_neg, abs_of_pos hb₀]
          linarith [ht.1]
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hi
    rw [hthin]
    exact hsmall₂
  · change (∑ i ∈ Finset.univ.map f, ‖q i‖) < _
    rw [Finset.sum_map]
    simpa [hthin, nsmul_eq_mul, s] using hs
  · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    rw [hnorm]
    cases i with
    | inl i => exact (hi (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim
    | inr i => exact hhard i

end QG.Scalar.Scattering
