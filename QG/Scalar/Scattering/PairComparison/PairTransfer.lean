import QG.Scalar.Scattering.PhaseSpace.Rest

/-! Small internal momentum transfers of rest-frame pairs. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

/-- An internal block of small squared mass has small momentum in the rest frame. -/
theorem opposite_small_transfer (m : ℝ) (hm : 0 < m) (u v : Angle)
    (B : Finset (PairIndex 2 2)) (hB : B ∈ internal (PairIndex 2 2)) :
    let r := (1 - ⟪u.val, v.val⟫_ℝ) / 2
    let k := signedLegs (opposite m u.val) (opposite m v.val)
    |squareMass k B| < m ^ 2 / 2 → ‖∑ i ∈ B, k i‖ ≤ 2 * m * Real.sqrt (r * (1 - r)) := by
  classical
  let r := (1 - ⟪u.val, v.val⟫_ℝ) / 2
  let k := signedLegs (opposite m u.val) (opposite m v.val)
  let z := ∑ i ∈ B, k i
  change |minkowski z z| < m ^ 2 / 2 → ‖z‖ ≤ 2 * m * Real.sqrt (r * (1 - r))
  intro hsmall
  have hleg (w : Angle) (a : Fin 2) : ‖opposite m w.val a‖ = m / 2 := by
    fin_cases a
    · change ‖(m / 2) • w.val‖ = m / 2
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos hm]
    · change ‖(-m / 2) • w.val‖ = m / 2
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos hm]
  have hrest (w : Angle) (a b : Fin 2) (hab : a ≠ b) :
      nullVec (opposite m w.val a) + nullVec (opposite m w.val b) = (m, 0) := by
    have hpair : ({a, b} : Finset (Fin 2)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [Finset.card_pair hab])
    rw [← Finset.sum_pair (f := fun i => nullVec (opposite m w.val i)) hab, hpair]
    exact opposite_total m hm w
  have hmass_rest (b : ℝ) : |minkowski (b, 0) (b, 0)| = b ^ 2 := by
    simp only [minkowski, inner_zero_left, add_zero, neg_mul, abs_neg, ← pow_two,
      abs_of_nonneg (sq_nonneg b)]
  have hmixed (a b : Fin 2) :
      let P := k (.inl a) + k (.inr b)
      P.1 = 0 ∧ (minkowski P P = m ^ 2 * r ∨ minkowski P P = m ^ 2 * (1 - r)) := by
    have htime : (k (.inl a) + k (.inr b)).1 = 0 := by
      simp only [k, signedLegs, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, nullVec,
        Prod.fst_add, Prod.fst_neg, hleg, add_neg_cancel]
    refine ⟨htime, ?_⟩
    simp only [minkowski, htime, neg_zero, zero_mul, zero_add]
    simp only [k, signedLegs, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, nullVec,
      Prod.snd_add, Prod.snd_neg, inner_add_left, inner_add_right, inner_neg_left,
      inner_neg_right, real_inner_self_eq_norm_sq, hleg]
    fin_cases a <;> fin_cases b
    all_goals
      norm_num [opposite]
      simp only [real_inner_smul_left, real_inner_smul_right, real_inner_comm v.val u.val, r]
      ring_nf
      simp
  have hclass : z.1 = 0 ∧ (minkowski z z = m ^ 2 * r ∨ minkowski z z = m ^ 2 * (1 - r)) := by
    have hcard : B.card = 2 := by
      have h := (Finset.mem_filter.mp hB).2
      simp only [PairIndex, Fintype.card_sum, Fintype.card_fin] at h
      omega
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hcard
    dsimp only [z] at hsmall ⊢
    rw [Finset.sum_pair hij] at hsmall ⊢
    rcases i with i | i <;> rcases j with j | j
    · have hp : k (.inl i) + k (.inl j) = (m, 0) :=
        hrest u i j (fun h => hij (congrArg Sum.inl h))
      rw [hp, hmass_rest] at hsmall
      linarith only [hsmall, sq_pos_of_pos hm]
    · exact hmixed i j
    · rw [add_comm]
      exact hmixed j i
    · have hp : k (.inr i) + k (.inr j) = (-m, 0) := by
        change -nullVec (opposite m v.val i) + -nullVec (opposite m v.val j) = _
        rw [← neg_add, hrest v i j (fun h => hij (congrArg Sum.inr h))]
        simp
      rw [hp, hmass_rest, neg_sq] at hsmall
      linarith only [hsmall, sq_pos_of_pos hm]
  obtain ⟨htime, hmass⟩ := hclass
  have hsq : minkowski z z = ‖z‖ ^ 2 := by
    simp [minkowski, htime, Prod.norm_def]
  have hestimate (a : ℝ) (ha : minkowski z z = m ^ 2 * a) :
      ‖z‖ ≤ 2 * m * Real.sqrt (a * (1 - a)) := by
    have hm₂ := sq_pos_of_pos hm
    have hz : 0 ≤ minkowski z z := hsq.symm ▸ sq_nonneg ‖z‖
    have ha₀ : 0 ≤ a := (mul_nonneg_iff_of_pos_left hm₂).mp (ha ▸ hz)
    have haHalf : a < 1 / 2 := by
      apply (mul_lt_mul_iff_of_pos_left hm₂).mp
      rw [abs_of_nonneg hz, ha, div_eq_mul_one_div] at hsmall
      exact hsmall
    have hprod : 0 ≤ a * (1 - a) := mul_nonneg ha₀ (by linarith only [haHalf])
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← hsq, ha, mul_pow, Real.sq_sqrt hprod]
    calc
      m ^ 2 * a ≤ m ^ 2 * (a * (4 * (1 - a))) := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right ha₀ (by linarith only [haHalf])) hm₂.le
      _ = _ := by ring
  rcases hmass with hmass | hmass
  · exact hestimate r hmass
  · simpa only [sub_sub_cancel, mul_comm (1 - r) r] using hestimate (1 - r) hmass

end QG.Scalar.Scattering
