import QG.Scalar.Dynamics.Einstein.Transport.OrbitFlightEntry

/-! Finite entrance sizes for the inverse tangent on bounded waits. -/

namespace QG.Scalar.Dynamics.Einstein

set_option autoImplicit false

/-- The dyadic entrance sizes cover bounded dates when the size and date
satisfy the product bound with a factor of two to spare. -/
theorem orbit_time_cover {d T : ℝ} (hd : 0 < d) (hT : 0 < T) (B : ℝ) :
    ∃ D : Set ℝ, D.Finite ∧ D ⊆ Set.Ioc 0 d ∧
      ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ d → 0 ≤ t → t ≤ B → t * s ≤ T / 2 →
        ∃ δ ∈ D, s ≤ δ ∧ t ≤ T / δ := by
  let radius (n : ℕ) := d / (2 : ℝ)^n
  have hRadius (n : ℕ) : 0 < radius n := div_pos hd (by positivity)
  have hTime (n : ℕ) : T / radius n = (2 : ℝ)^n * (T / d) := by
    dsimp only [radius]
    rw [div_div_eq_mul_div]
    ring
  have hCover (N : ℕ) : ∀ {s t : ℝ}, 0 ≤ s → s ≤ d →
      t ≤ (2 : ℝ)^N * (T / d) → t * s ≤ T / 2 →
      ∃ n ≤ N, s ≤ radius n ∧ t ≤ T / radius n := by
    induction N with
    | zero =>
      intro s t _ hsd htTop _
      exact ⟨0, le_rfl, by simpa [radius] using hsd, htTop.trans_eq (hTime 0).symm⟩
    | succ N ih =>
      intro s t hs hsd htTop hProd
      by_cases hPrevious : t ≤ (2 : ℝ)^N * (T / d)
      · obtain ⟨n, hn, hsn, htn⟩ := ih hs hsd hPrevious hProd
        exact ⟨n, hn.trans (Nat.le_succ N), hsn, htn⟩
      · have hHalf : radius (N + 1) = radius N / 2 := by
          simp only [radius, pow_succ, div_div]
        have hThreshold : ((2 : ℝ)^N * (T / d)) * radius (N + 1) = T / 2 := by
          rw [← hTime N, hHalf]
          field_simp [(hRadius N).ne']
        have hPositive : 0 < (2 : ℝ)^N * (T / d) := by positivity
        have hsn : s ≤ radius (N + 1) := by
          apply le_of_mul_le_mul_left _ hPositive
          rw [hThreshold]
          exact (mul_le_mul_of_nonneg_right (le_of_not_ge hPrevious) hs).trans hProd
        exact ⟨N + 1, le_rfl, hsn, htTop.trans_eq (hTime (N + 1)).symm⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (B / (T / d)) (by norm_num : (1 : ℝ) < 2)
  have hB := (div_lt_iff₀ (div_pos hT hd)).mp hN
  refine ⟨radius '' Set.Iic N, (Set.finite_Iic N).image radius, ?_, ?_⟩
  · rintro _ ⟨n, _, rfl⟩
    exact ⟨hRadius n, div_le_self hd.le (one_le_pow₀ (by norm_num))⟩
  · intro s t hs hsd _ htB hProd
    obtain ⟨n, hn, hsn, htn⟩ := hCover N hs hsd (htB.trans hB.le) hProd
    exact ⟨radius n, ⟨n, Set.mem_Iic.mpr hn, rfl⟩, hsn, htn⟩

end QG.Scalar.Dynamics.Einstein
