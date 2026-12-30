import QG.Scalar.Fields.Flight.Time.FlightFrameTimeFractions

/-! Compact normalized frequencies for the positive, near, and far Ward modes. -/

noncomputable section

namespace QG.Scalar.Fields

open Records Set

set_option autoImplicit false

def FlightFrameWardIndex (δ T : ℝ) (k : ℤ) (s : ℝ) : Prop :=
  0 ≤ k ∨ |dialCenteredFreq T k| < δ*(1+s^2) ∨ 1+s^2 < δ*|dialCenteredFreq T k|

theorem flight_frame_ward_fractions {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) :
    ∃ δ > (0:ℝ), ∃ K : Set (ℝ × ℝ), IsCompact K ∧
      (∀ q ∈ K, ∀ d : ℝ, ε ≤ d → d ≤ M → q.2 + q.1*d ≠ 0) ∧
      ∀ {T l s : ℝ}, 0 < T → 2 ≤ l → s^2 ≤ 3*l^2 + 10 → l^2 ≤ 4*(s^2+10) →
        ∀ k : ℤ, FlightFrameWardIndex δ T k s →
        let w := dialCenteredFreq T k
        let D := l^2 + |w|
        (l^2/D, w/D) ∈ K ∧ 0 < D ∧
        ∀ d : ℝ, w + l^2*d = D * (w/D + l^2/D*d) := by
  let δ := min (ε / 12) (1 / (40 * (1 + M)))
  have hDen : 0 < 40 * (1 + M) := by positivity
  have hδ : 0 < δ := lt_min (by positivity) (one_div_pos.mpr hDen)
  have hδNear : δ ≤ ε / 12 := min_le_left _ _
  have hδFar : δ ≤ 1 / (40 * (1 + M)) := min_le_right _ _
  obtain ⟨Kpos, hKpos, hPos, hMemPos⟩ := flight_frame_time_fractions hε
  let Kneg := (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩
    ({q : ℝ × ℝ | q.1 + |q.2| = 1} ∩ {q : ℝ × ℝ | q.2 ≤ -(1 + M) * q.1})
  have hKneg : IsCompact Kneg := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_eq (continuous_fst.add continuous_snd.abs) continuous_const).inter
      (isClosed_le continuous_snd (continuous_const.mul continuous_fst)))
  refine ⟨δ, hδ, Kpos ∪ Kneg, hKpos.union hKneg, ?_, ?_⟩
  · intro q hq d hd hdM
    rcases hq with hq | hq
    · exact (hPos q hq d hd).ne'
    · have hx : 0 ≤ q.1 := hq.1.1.1
      have hsum : q.1 + |q.2| = 1 := hq.2.1
      have hy : q.2 ≤ -(1 + M) * q.1 := hq.2.2
      have hMul := mul_le_mul_of_nonneg_left hdM hx
      intro hZero
      have hxZero : q.1 = 0 := by nlinarith only [hZero, hx, hy, hMul]
      rw [hxZero, zero_mul, add_zero] at hZero
      simp [hxZero, hZero] at hsum
  · intro T l s hT hl hs hScale k hIndex w D
    by_cases hClose : 0 ≤ k ∨ |w| < ε / 12 * (1 + s^2)
    · obtain ⟨hMem, hD, hEq⟩ := hMemPos hT hl hs k hClose
      exact ⟨Or.inl hMem, hD, hEq⟩
    have hFar : 1 + s^2 < δ * |w| := by
      rcases hIndex with hk | hNear | hFar
      · exact (hClose (Or.inl hk)).elim
      · exact (hClose (Or.inr (hNear.trans_le
          (mul_le_mul_of_nonneg_right hδNear (by positivity))))).elim
      · exact hFar
    have hw : w < 0 := by
      have hk : k < 0 := lt_of_not_ge fun hk => hClose (Or.inl hk)
      have hkReal : (k : ℝ) < 0 := by exact_mod_cast hk
      dsimp only [w, dialCenteredFreq]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hkReal) hT
    have hFarBound : (1 + s^2) * (40 * (1 + M)) < |w| := by
      have hDiv := hFar.trans_le (mul_le_mul_of_nonneg_right hδFar (abs_nonneg w))
      rw [div_mul_eq_mul_div, one_mul] at hDiv
      exact (lt_div_iff₀ hDen).mp hDiv
    have hlBound : l^2 ≤ 40 * (1 + s^2) := by
      nlinarith only [hScale, sq_nonneg s]
    have hFreq : w ≤ -(1 + M) * l^2 := by
      have hCap : (1 + M) * l^2 ≤ |w| := calc
        _ ≤ (1 + M) * (40 * (1 + s^2)) := mul_le_mul_of_nonneg_left hlBound (by positivity)
        _ = (1 + s^2) * (40 * (1 + M)) := by ring
        _ ≤ _ := hFarBound.le
      rw [abs_of_neg hw] at hCap
      linarith only [hCap]
    have hlSq : 0 < l^2 := pow_pos ((by norm_num : (0 : ℝ) < 2).trans_le hl) 2
    have hD : 0 < D := add_pos_of_pos_of_nonneg hlSq (abs_nonneg w)
    have hFirst : l^2 / D ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg hlSq.le hD.le, (div_le_iff₀ hD).2 ?_⟩
      simpa only [one_mul, D] using le_add_of_nonneg_right (abs_nonneg w)
    have hSecond : |w / D| ≤ 1 := by
      rw [abs_div, abs_of_pos hD]
      apply (div_le_iff₀ hD).2
      simpa only [one_mul, D] using le_add_of_nonneg_left hlSq.le
    refine ⟨Or.inr ⟨⟨hFirst, abs_le.mp hSecond⟩, ?_, ?_⟩, hD, ?_⟩
    · change l^2 / D + |w / D| = 1
      rw [abs_div, abs_of_pos hD, ← add_div]
      exact div_self hD.ne'
    · change w / D ≤ -(1 + M) * (l^2 / D)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hFreq hD.le
    · intro d
      field_simp [hD.ne']

end QG.Scalar.Fields
