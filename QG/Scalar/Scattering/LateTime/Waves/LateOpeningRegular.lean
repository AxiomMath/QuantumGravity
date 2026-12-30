import QG.Scalar.Scattering.LateTime.Waves.LateOpeningRep

/-! Bounds on the Cartesian opening when the incident amplitude vanishes
below the range where the shear kernel is controlled. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition

private theorem lateOpening_mark_norm (j : MarkKind) (d : Component) :
    ‖datedFlightMark j d‖ ≤ 2 := by
  cases j with
  | real => by_cases hd : d = sc <;> norm_num [datedFlightMark, hd, norm_mul]
  | imaginary => by_cases hd : d = sc <;> norm_num [datedFlightMark, hd, norm_mul]
  | both => norm_num [datedFlightMark]

/-- The incident amplitude supplies the bound across the threshold on
total momentum. The resulting opening is globally Lipschitz and supported
on the two closed unit balls. -/
theorem late_opening_regular (c : Constants) (cut : ShearCut) {δ B D : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hK : ∀ x y d, let K := lateShearEntry c cut x y d;
      (∀ p, δ ≤ ‖p.1+p.2‖ → ‖K p‖ ≤ B) ∧
      (∀ p q, δ ≤ ‖p.1+p.2‖ → δ ≤ ‖q.1+q.2‖ → ‖K p - K q‖ ≤ B*‖p-q‖) ∧
      (∀ p, 1 < ‖p.1‖ ∨ 1 < ‖p.2‖ → K p = 0))
    (j : MarkKind) (g : Amp)
    (hg : ∀ d, (∀ k, ‖g k d‖ ≤ D) ∧
      (∀ k l, ‖g k d - g l d‖ ≤ D*‖k-l‖) ∧ (∀ k, ‖k‖ < δ → g k d = 0))
    (i : Spins 2) :
    let F := lateOpeningRep c cut j g i
    let L := (8 * (Fintype.card Component : ℝ)) * B * D
    (∀ p, ‖F p‖ ≤ L) ∧ (∀ p q, ‖F p - F q‖ ≤ L*‖p-q‖) ∧
      (∀ p, 1 < ‖p.1‖ ∨ 1 < ‖p.2‖ → F p = 0) := by
  classical
  let total (p : Space3 × Space3) := p.1+p.2
  let K (d : Component) (p : Space3 × Space3) :=
    lateShearEntry c cut (i 0) (i 1) d p + lateShearEntry c cut (i 1) (i 0) d p.swap
  let a (d : Component) (p : Space3 × Space3) := datedFlightMark j d * g (total p) d
  let R (d : Component) (p : Space3 × Space3) := K d p * a d p
  have hSwap (p q : Space3 × Space3) : ‖p.swap - q.swap‖ = ‖p-q‖ := by
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Prod.swap, max_comm]
  have hTotalSwap (p : Space3 × Space3) : total p.swap = total p := add_comm _ _
  have hTotal (p q : Space3 × Space3) : ‖total p - total q‖ ≤ 2*‖p-q‖ := by
    calc
      _ = ‖(p-q).1 + (p-q).2‖ := by
        dsimp only [total, Prod.fst_sub, Prod.snd_sub]
        abel_nf
      _ ≤ ‖(p-q).1‖ + ‖(p-q).2‖ := norm_add_le _ _
      _ ≤ ‖p-q‖ + ‖p-q‖ := add_le_add (norm_fst_le _) (norm_snd_le _)
      _ = _ := by ring
  have hKBound (d : Component) (p : Space3 × Space3) (hp : δ ≤ ‖total p‖) :
      ‖K d p‖ ≤ 2*B := by
    have hps : δ ≤ ‖total p.swap‖ := (hTotalSwap p).symm ▸ hp
    calc
      _ ≤ ‖lateShearEntry c cut (i 0) (i 1) d p‖ +
          ‖lateShearEntry c cut (i 1) (i 0) d p.swap‖ := norm_add_le _ _
      _ ≤ B+B := add_le_add ((hK _ _ d).1 p hp) ((hK _ _ d).1 p.swap hps)
      _ = _ := by ring
  have hKLip (d : Component) (p q : Space3 × Space3)
      (hp : δ ≤ ‖total p‖) (hq : δ ≤ ‖total q‖) : ‖K d p - K d q‖ ≤ 2*B*‖p-q‖ := by
    have hps : δ ≤ ‖total p.swap‖ := (hTotalSwap p).symm ▸ hp
    have hqs : δ ≤ ‖total q.swap‖ := (hTotalSwap q).symm ▸ hq
    let U := lateShearEntry c cut (i 0) (i 1) d
    let V := lateShearEntry c cut (i 1) (i 0) d
    calc
      _ = ‖(U p - U q) + (V p.swap - V q.swap)‖ := by
        change ‖(U p + V p.swap) - (U q + V q.swap)‖ = _
        rw [add_sub_add_comm]
      _ ≤ ‖U p - U q‖ + ‖V p.swap - V q.swap‖ := norm_add_le _ _
      _ ≤ B*‖p-q‖ + B*‖p.swap-q.swap‖ :=
        add_le_add ((hK _ _ d).2.1 p q hp hq) ((hK _ _ d).2.1 p.swap q.swap hps hqs)
      _ = _ := by rw [hSwap]; ring
  have haBound (d : Component) (p : Space3 × Space3) : ‖a d p‖ ≤ 2*D := by
    dsimp only [a]
    rw [norm_mul]
    exact mul_le_mul (lateOpening_mark_norm j d) ((hg d).1 _) (norm_nonneg _) (by norm_num)
  have haLip (d : Component) (p q : Space3 × Space3) : ‖a d p - a d q‖ ≤ 4*D*‖p-q‖ := by
    calc
      _ = ‖datedFlightMark j d‖ * ‖g (total p) d - g (total q) d‖ := by
        dsimp only [a]
        rw [← mul_sub, norm_mul]
      _ ≤ 2 * (D * ‖total p - total q‖) :=
        mul_le_mul (lateOpening_mark_norm j d) ((hg d).2.1 _ _) (norm_nonneg _) (by norm_num)
      _ ≤ 2 * (D * (2*‖p-q‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hTotal p q) hD) (by norm_num)
      _ = _ := by ring
  have haZero (d : Component) (p : Space3 × Space3) (hp : ‖total p‖ < δ) : a d p = 0 := by
    dsimp only [a]
    rw [(hg d).2.2 _ hp, mul_zero]
  have hRBound (d : Component) (p : Space3 × Space3) : ‖R d p‖ ≤ 4*B*D := by
    by_cases hp : δ ≤ ‖total p‖
    · calc
        _ = ‖K d p‖ * ‖a d p‖ := norm_mul _ _
        _ ≤ (2*B)*(2*D) := mul_le_mul (hKBound d p hp) (haBound d p) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · dsimp only [R]
      rw [haZero d p (lt_of_not_ge hp), mul_zero, norm_zero]
      positivity
  have hRMixed (d : Component) (p q : Space3 × Space3)
      (hp : δ ≤ ‖total p‖) (hq : ‖total q‖ < δ) : ‖R d p - R d q‖ ≤ 12*B*D*‖p-q‖ := by
    have he : R d p - R d q = K d p * (a d p - a d q) := by
      simp only [R, haZero d q hq, mul_zero, sub_zero]
    rw [he, norm_mul]
    calc
      _ ≤ (2*B)*(4*D*‖p-q‖) :=
        mul_le_mul (hKBound d p hp) (haLip d p q) (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        have hh : 0 ≤ B*D*‖p-q‖ := by positivity
        nlinarith only [hh]
  have hRLip (d : Component) (p q : Space3 × Space3) : ‖R d p - R d q‖ ≤ 12*B*D*‖p-q‖ := by
    by_cases hp : δ ≤ ‖total p‖ <;> by_cases hq : δ ≤ ‖total q‖
    · have he : R d p - R d q =
          (K d p - K d q) * a d p + K d q * (a d p - a d q) := by
        dsimp only [R]
        ring
      rw [he]
      calc
        _ ≤ ‖(K d p - K d q) * a d p‖ + ‖K d q * (a d p - a d q)‖ := norm_add_le _ _
        _ ≤ (2*B*‖p-q‖)*(2*D) + (2*B)*(4*D*‖p-q‖) := by
          simp only [norm_mul]
          exact add_le_add
            (mul_le_mul (hKLip d p q hp hq) (haBound d p) (norm_nonneg _) (by positivity))
            (mul_le_mul (hKBound d q hq) (haLip d p q) (norm_nonneg _) (by positivity))
        _ = _ := by ring
    · exact hRMixed d p q hp (lt_of_not_ge hq)
    · have h := hRMixed d q p hq (lt_of_not_ge hp)
      rwa [norm_sub_rev (R d q) (R d p), norm_sub_rev q p] at h
    · simp only [R, haZero d p (lt_of_not_ge hp), haZero d q (lt_of_not_ge hq),
        mul_zero, sub_zero, norm_zero]
      positivity
  have hTwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hCard : 0 ≤ (Fintype.card Component : ℝ) := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · intro p
    change ‖(∑ d, R d p) / 2‖ ≤ _
    rw [norm_div, hTwo]
    calc
      _ ≤ (∑ _ : Component, 4*B*D) / 2 := by
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => hRBound d p)
      _ = (2*(Fintype.card Component : ℝ))*B*D := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        gcongr
        norm_num
  · intro p q
    change ‖(∑ d, R d p) / 2 - (∑ d, R d q) / 2‖ ≤ _
    rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, hTwo]
    calc
      _ ≤ (∑ _ : Component, 12*B*D*‖p-q‖) / 2 := by
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => hRLip d p q)
      _ = (6*(Fintype.card Component : ℝ))*B*D*‖p-q‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        gcongr
        norm_num
  · intro p hp
    change (∑ d, R d p) / 2 = 0
    rw [Finset.sum_eq_zero (fun d _ => ?_), zero_div]
    dsimp only [R, K]
    rw [(hK _ _ d).2.2 p hp, (hK _ _ d).2.2 p.swap hp.symm, add_zero, zero_mul]

end QG.Scalar.Scattering
