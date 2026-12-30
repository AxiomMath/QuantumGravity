import QG.Scalar.Measurements.Stations.Waves.StationWaveTestShift

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A finite band of decay estimates controls every shifted frequency after weighting. -/
theorem stationWaveTestFinite {l δ : ℝ} (hl : 0 < l) (hδ : 0 < δ) (p : ℕ) :
    ∃ ρ > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ {S : ℝ}, 1 ≤ S →
    ∀ {k : ℤ}, (0 ≤ k ∨ |Records.dialCenteredFreq l k| < ρ*S) →
    ∃ E : Finset ℤ, ∀ {M : ℝ}, 0 ≤ M → ∀ {u : ℤ → ℝ},
      (∀ i : ℤ, u i ≤ M * (S+|(i:ℝ)|)^p) →
      (∀ i ∈ E, (0 ≤ i ∨ |Records.dialCenteredFreq l i| < δ*S) →
        u i ≤ M / (S+|(i:ℝ)|)^15) →
      ∀ j : ℤ, u (k+j) ≤ (C*M/(S+|(k:ℝ)|)^15) * (1+|(j:ℝ)|)^(p+15) := by
  obtain ⟨ρ, hρ, L, hL, hshift⟩ := stationWaveTestShift hl hδ
  let A : ℝ := max L 2
  have hA : 1 ≤ A := hL.trans (le_max_left L 2)
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  refine ⟨ρ, hρ, A^(p+15), pow_nonneg hA0 _, ?_⟩
  intro S hS k hk
  let w (i : ℤ) : ℝ := S + |(i : ℝ)|
  let N : ℤ := ⌈w k⌉
  let E := Finset.Icc (k - N) (k + N)
  refine ⟨E, ?_⟩
  intro M hM u hgrowth hdecay j
  let v : ℝ := 1 + |(j : ℝ)|
  change u (k+j) ≤ (A^(p+15)*M/(w k)^15) * v^(p+15)
  have hw (i : ℤ) : 0 < w i := by
    dsimp only [w]
    linarith [abs_nonneg (i : ℝ)]
  have hv : 1 ≤ v := by
    dsimp only [v]
    linarith [abs_nonneg (j : ℝ)]
  have hv0 : 0 ≤ v := zero_le_one.trans hv
  have hcases :
      (k + j ∈ E ∧ (0 ≤ k + j ∨ |Records.dialCenteredFreq l (k+j)| < δ*S) ∧
        w k ≤ v * w (k+j)) ∨
      (w k ≤ A * v ∧ w (k+j) ≤ A * v) := by
    by_cases hnear : |(j : ℝ)| < w k
    · rcases hshift hS hk j with ⟨hwindow, hcompare⟩ | ⟨hbase, hshifted⟩
      · have hj : |(j : ℝ)| ≤ (N : ℝ) := hnear.le.trans (Int.le_ceil _)
        obtain ⟨hlower, hupper⟩ := abs_le.mp hj
        have hjLower : -N ≤ j := by exact_mod_cast hlower
        have hjUpper : j ≤ N := by exact_mod_cast hupper
        have hmem : k + j ∈ E := by
          change k + j ∈ Finset.Icc (k - N) (k + N)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact Or.inl ⟨hmem, hwindow, hcompare⟩
      · have hLA : L * v ≤ A * v := mul_le_mul_of_nonneg_right (le_max_left L 2) hv0
        exact Or.inr ⟨hbase.trans hLA, hshifted.trans hLA⟩
    · have hfar : w k ≤ |(j : ℝ)| := le_of_not_gt hnear
      have htriangle : w (k+j) ≤ w k + |(j : ℝ)| := by
        dsimp only [w]
        rw [Int.cast_add]
        linarith only [abs_add_le (k : ℝ) (j : ℝ)]
      have h2A : 2 * v ≤ A * v := mul_le_mul_of_nonneg_right (le_max_right L 2) hv0
      refine Or.inr ⟨le_trans ?_ h2A, le_trans ?_ h2A⟩
      · dsimp only [v]
        linarith only [hfar, abs_nonneg (j : ℝ)]
      · dsimp only [v]
        linarith only [hfar, htriangle]
  have hAv0 : 0 ≤ A * v := mul_nonneg hA0 hv0
  have hweighted : (w k)^15 * u (k+j) ≤ M * (A*v)^(p+15) := by
    rcases hcases with ⟨hmem, hwindow, hcompare⟩ | ⟨hbase, hshifted⟩
    · have hvA : v ≤ A * v := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hA hv0
      have hpow : v^15 ≤ (A*v)^(p+15) :=
        (pow_le_pow_left₀ hv0 hvA 15).trans
          (pow_le_pow_right₀ (hv.trans hvA) (by omega))
      calc
        (w k)^15 * u (k+j) ≤ (w k)^15 * (M / (w (k+j))^15) :=
          mul_le_mul_of_nonneg_left (hdecay _ hmem hwindow) (pow_nonneg (hw k).le _)
        _ ≤ (v * w (k+j))^15 * (M / (w (k+j))^15) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw k).le hcompare _)
            (div_nonneg hM (pow_nonneg (hw (k+j)).le _))
        _ = M * v^15 := by
          rw [mul_pow]
          field_simp [ne_of_gt (hw (k+j))]
        _ ≤ M * (A*v)^(p+15) := mul_le_mul_of_nonneg_left hpow hM
    · calc
        (w k)^15 * u (k+j) ≤ (w k)^15 * (M * (w (k+j))^p) :=
          mul_le_mul_of_nonneg_left (hgrowth _) (pow_nonneg (hw k).le _)
        _ = M * ((w (k+j))^p * (w k)^15) := by ring
        _ ≤ M * ((A*v)^p * (A*v)^15) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (pow_le_pow_left₀ (hw (k+j)).le hshifted _)
              (pow_le_pow_left₀ (hw k).le hbase _)
              (pow_nonneg (hw k).le _) (pow_nonneg hAv0 _)) hM
        _ = M * (A*v)^(p+15) := by rw [pow_add]
  calc
    u (k+j) ≤ (M * (A*v)^(p+15)) / (w k)^15 :=
      (le_div_iff₀ (pow_pos (hw k) _)).2 (by simpa only [mul_comm] using hweighted)
    _ = (A^(p+15)*M/(w k)^15) * v^(p+15) := by
      rw [mul_pow]
      ring

end QG.Scalar.Measurements.Stations
