import QG.Scalar.BlackHoles.Records.Histories.DialWidth

/-! Compact normalized frequencies for the direct wave outside the suppression region. -/

noncomputable section

namespace QG.Scalar.Fields

open Records Set

set_option autoImplicit false

theorem flight_frame_time_fractions {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧
      (∀ q ∈ K, ∀ d : ℝ, δ ≤ d → 0 < q.2 + q.1*d) ∧
      ∀ {T l s : ℝ}, 0 < T → 2 ≤ l → s^2 ≤ 3*l^2 + 10 →
        ∀ k : ℤ, 0 ≤ k ∨ |dialCenteredFreq T k| < δ/12*(1+s^2) →
        let w := dialCenteredFreq T k
        let D := l^2 + |w|
        (l^2/D, w/D) ∈ K ∧ 0 < D ∧
        ∀ d : ℝ, w + l^2*d = D * (w/D + l^2/D*d) := by
  let K := (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩
    ({q : ℝ × ℝ | q.1 + |q.2| = 1} ∩ {q : ℝ × ℝ | -(δ / 2) * q.1 ≤ q.2})
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_eq (continuous_fst.add continuous_snd.abs) continuous_const).inter
      (isClosed_le (continuous_const.mul continuous_fst) continuous_snd))
  refine ⟨K, hK, ?_, ?_⟩
  · intro q hq d hd
    have hx : 0 ≤ q.1 := hq.1.1.1
    have hsum : q.1 + |q.2| = 1 := hq.2.1
    have hy : -(δ / 2) * q.1 ≤ q.2 := hq.2.2
    by_cases hxPos : 0 < q.1
    · nlinarith only [mul_pos hδ hxPos, mul_le_mul_of_nonneg_left hd hx, hy]
    · have hxZero : q.1 = 0 := le_antisymm (le_of_not_gt hxPos) hx
      rw [hxZero, mul_zero] at hy
      rw [hxZero, zero_add, abs_of_nonneg hy] at hsum
      rw [hxZero, hsum, zero_mul, add_zero]
      exact zero_lt_one
  · intro T l s hT hl hs k hk w D
    have hlPos : 0 < l := (by norm_num : (0 : ℝ) < 2).trans_le hl
    have hlSq : 0 < l ^ 2 := pow_pos hlPos 2
    have hD : 0 < D := add_pos_of_pos_of_nonneg hlSq (abs_nonneg w)
    have hScale : 1 + s ^ 2 ≤ 6 * l ^ 2 := by
      have hlFour := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hl 2
      nlinarith only [hs, hlFour]
    have hFreq : -(δ / 2) * l ^ 2 ≤ w := by
      rcases hk with hk | hk
      · have hkReal : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hw : 0 ≤ w := by
          dsimp [w, dialCenteredFreq]
          positivity
        nlinarith only [hw, mul_nonneg hδ.le hlSq.le]
      · have hCap : (δ / 12) * (1 + s ^ 2) ≤ (δ / 2) * l ^ 2 := by
          calc
            _ ≤ (δ / 12) * (6 * l ^ 2) :=
              mul_le_mul_of_nonneg_left hScale (by positivity)
            _ = _ := by ring
        have hw : |w| ≤ (δ / 2) * l ^ 2 := hk.le.trans hCap
        linarith only [neg_abs_le w, hw]
    have hFirst : l ^ 2 / D ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg hlSq.le hD.le, (div_le_iff₀ hD).2 ?_⟩
      simpa only [one_mul, D] using le_add_of_nonneg_right (abs_nonneg w)
    have hSecond : |w / D| ≤ 1 := by
      rw [abs_div, abs_of_pos hD]
      apply (div_le_iff₀ hD).2
      simpa only [one_mul, D] using le_add_of_nonneg_left hlSq.le
    refine ⟨⟨⟨hFirst, abs_le.mp hSecond⟩, ?_, ?_⟩, hD, ?_⟩
    · change l ^ 2 / D + |w / D| = 1
      rw [abs_div, abs_of_pos hD, ← add_div]
      exact div_self hD.ne'
    · change -(δ / 2) * (l ^ 2 / D) ≤ w / D
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hFreq hD.le
    · intro d
      field_simp [hD.ne']

end QG.Scalar.Fields
