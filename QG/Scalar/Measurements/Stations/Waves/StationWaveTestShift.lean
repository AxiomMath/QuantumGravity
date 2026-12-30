import QG.Scalar.BlackHoles.Records.Histories.DialWidth

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A Fourier shift either stays in the wider station window or controls both weights. -/
theorem stationWaveTestShift {l δ : ℝ} (hl : 0 < l) (hδ : 0 < δ) :
    ∃ ρ > (0:ℝ), ∃ L ≥ (1:ℝ), ∀ {S : ℝ}, 1 ≤ S →
    ∀ {k : ℤ}, (0 ≤ k ∨ |Records.dialCenteredFreq l k| < ρ*S) →
    ∀ j : ℤ,
      ((0 ≤ k+j ∨ |Records.dialCenteredFreq l (k+j)| < δ*S) ∧
        S+|(k:ℝ)| ≤ (1+|(j:ℝ)|)*(S+|((k+j:ℤ):ℝ)|)) ∨
      (S+|(k:ℝ)| ≤ L*(1+|(j:ℝ)|) ∧ S+|((k+j:ℤ):ℝ)| ≤ L*(1+|(j:ℝ)|)) := by
  let c := 2 * Real.pi / l
  have hc : 0 < c := div_pos (mul_pos (by norm_num) Real.pi_pos) hl
  have hfreq (m : ℤ) : |Records.dialCenteredFreq l m| = c * |(m : ℝ)| := by
    have hformula : Records.dialCenteredFreq l m = c * (m : ℝ) := by
      unfold Records.dialCenteredFreq c
      ring
    rw [hformula, abs_mul, abs_of_pos hc]
  have hfactor : 0 ≤ 2 * c / δ := by positivity
  refine ⟨δ / 2, by positivity, 3 + 2 * c / δ, by linarith, ?_⟩
  intro S hS k hk j
  have hj : 0 ≤ |(j : ℝ)| := abs_nonneg _
  have hkTriangle : |(k : ℝ)| ≤ |((k + j : ℤ) : ℝ)| + |(j : ℝ)| := by
    have hcast : (k : ℝ) = ((k + j : ℤ) : ℝ) + -(j : ℝ) := by
      rw [Int.cast_add]
      ring
    conv_lhs => rw [hcast]
    simpa only [abs_neg] using abs_add_le ((k + j : ℤ) : ℝ) (-(j : ℝ))
  by_cases hwindow : 0 ≤ k + j ∨ |Records.dialCenteredFreq l (k + j)| < δ * S
  · refine Or.inl ⟨hwindow, ?_⟩
    have hbase : 1 ≤ S + |((k + j : ℤ) : ℝ)| := by
      linarith [abs_nonneg (((k + j : ℤ) : ℝ))]
    have hmul := mul_le_mul_of_nonneg_left hbase hj
    nlinarith only [hkTriangle, hmul]
  · have hnegative : k + j < 0 := lt_of_not_ge (fun h => hwindow (Or.inl h))
    have hnegativeReal : ((k + j : ℤ) : ℝ) < 0 := by exact_mod_cast hnegative
    have hlarge : δ * S ≤ c * |((k + j : ℤ) : ℝ)| := by
      rw [← hfreq]
      exact le_of_not_gt (fun h => hwindow (Or.inr h))
    have hshift : |((k + j : ℤ) : ℝ)| ≤ 2 * |(j : ℝ)| := by
      rcases hk with hkNonneg | hkSmall
      · have hkReal : 0 ≤ (k : ℝ) := by exact_mod_cast hkNonneg
        rw [abs_of_neg hnegativeReal, Int.cast_add]
        linarith [neg_le_abs (j : ℝ)]
      · rw [hfreq] at hkSmall
        have hhalf : |(k : ℝ)| < |((k + j : ℤ) : ℝ)| / 2 := by
          by_contra! hhalf
          have hmul := mul_le_mul_of_nonneg_left hhalf hc.le
          linarith only [hkSmall, hlarge, hmul]
        have htriangle : |((k + j : ℤ) : ℝ)| ≤ |(k : ℝ)| + |(j : ℝ)| := by
          rw [Int.cast_add]
          exact abs_add_le _ _
        linarith
    have hSBound : S ≤ (2 * c / δ) * |(j : ℝ)| := by
      calc
        S ≤ (2 * c * |(j : ℝ)|) / δ := by
          apply (le_div_iff₀ hδ).2
          have hmul := mul_le_mul_of_nonneg_left hshift hc.le
          nlinarith only [hlarge, hmul]
        _ = (2 * c / δ) * |(j : ℝ)| := by ring
    have hL : 0 ≤ 3 + 2 * c / δ := by linarith
    have hbound : (3 + 2 * c / δ) * |(j : ℝ)| ≤
        (3 + 2 * c / δ) * (1 + |(j : ℝ)|) :=
      mul_le_mul_of_nonneg_left (by linarith) hL
    refine Or.inr ⟨?_, ?_⟩
    · apply le_trans _ hbound
      nlinarith only [hSBound, hkTriangle, hshift]
    · apply le_trans _ hbound
      nlinarith only [hSBound, hshift, hj]

end QG.Scalar.Measurements.Stations
