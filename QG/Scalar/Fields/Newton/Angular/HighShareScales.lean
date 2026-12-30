import QG.Scalar.Fields.Newton.Profiles.NewtonProfileJets

/-! Logarithmic compactness and the colour plateau at the two clock scales. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

set_option autoImplicit false

/-- Under a quadratic cap on the clock, the logarithmic strength ratio
has a convergent subsequence. -/
theorem high_share_log_subseq {ρ s n : ℕ → ℝ} {j : ℕ → ℕ} {K σ : ℝ}
    (hK : 0 < K) (hσ : 0 < σ) (hn : Tendsto n atTop atTop)
    (hj : ∀ᶠ m in atTop, n m ≤ (j m:ℝ) ∧ (j m:ℝ) ≤ 2*n m)
    (ht : Tendsto ρ atTop (𝓝 0)) (hScale : Tendsto (fun m => s m * (ρ m)^2) atTop (𝓝 σ))
    (hCap : ∀ᶠ m in atTop, s m ≤ K*(j m:ℝ)^2) :
    ∃ u : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun m => Real.log ((ρ (φ m))^2) / Real.log (n (φ m))) atTop (𝓝 u) := by
  let B := 4*K
  have hB : 0 < B := by dsimp only [B]; positivity
  have hSmall : ∀ᶠ m in atTop, (ρ m)^2 ≤ 1 :=
    (ht.pow 2).eventually_le_const (by norm_num)
  have hLower : ∀ᶠ m in atTop, σ/2 ≤ s m * (ρ m)^2 :=
    hScale.eventually_const_le (half_lt_self hσ)
  have hRatio : ∀ᶠ m in atTop, Real.log ((ρ m)^2) / Real.log (n m) ∈ Icc (-3 : ℝ) 0 := by
    filter_upwards [hSmall, hLower, hCap, hj, hn.eventually_gt_atTop 1,
      hn.eventually_ge_atTop (B / (σ/2))] with m hSmallM hLowerM hCapM hStageM hn₁ hnB
    have hn₀ := zero_lt_one.trans hn₁
    have hClock : s m ≤ B*(n m)^2 := calc
      _ ≤ K*(j m:ℝ)^2 := hCapM
      _ ≤ K*(2*n m)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hStageM.2 2) hK.le
      _ = _ := by dsimp only [B]; ring
    have hInv : ((n m)^3)⁻¹ ≤ (ρ m)^2 := by
      apply (mul_le_mul_iff_right₀ (mul_pos hB (pow_pos hn₀ 2))).mp
      calc
        (B*(n m)^2) * ((n m)^3)⁻¹ = B/n m := by field_simp [hn₀.ne']
        _ ≤ σ/2 := (div_le_iff₀ hn₀).mpr (by
          simpa only [mul_comm] using (div_le_iff₀ (half_pos hσ)).mp hnB)
        _ ≤ s m * (ρ m)^2 := hLowerM
        _ ≤ (B*(n m)^2) * (ρ m)^2 := mul_le_mul_of_nonneg_right hClock (sq_nonneg _)
    have hLog := Real.log_le_log (inv_pos.mpr (pow_pos hn₀ 3)) hInv
    rw [Real.log_inv, Real.log_pow] at hLog
    have hnLog := Real.log_pos hn₁
    refine ⟨(le_div_iff₀ hnLog).mpr ?_,
      div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (sq_nonneg _) hSmallM) hnLog.le⟩
    simpa only [Nat.cast_ofNat, neg_mul, one_mul] using hLog
  obtain ⟨u, _, φ, hφ, hLim⟩ := isCompact_Icc.tendsto_subseq' hRatio.frequently
  exact ⟨u, φ, hφ, hLim⟩

/-- Above the quadratic clock cap, the squared colour factor is eventually
equal to one on the shrinking strength. -/
theorem high_share_colour_off {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    {ρ s n : ℕ → ℝ} {j : ℕ → ℕ} {K σ : ℝ} (hK : 0 < K)
    (hn : Tendsto n atTop atTop)
    (hj : ∀ᶠ m in atTop, n m ≤ (j m:ℝ) ∧ (j m:ℝ) ≤ 2*n m)
    (hScale : Tendsto (fun m => s m * (ρ m)^2) atTop (𝓝 σ))
    (hOff : ∀ᶠ m in atTop, K*(j m:ℝ)^2 < s m) :
    ∀ᶠ m in atTop, (newtonColourLogFactor δ a (n m) ((ρ m)^2))^2 = 1 := by
  let B := (σ+1)/K
  have hUpper : ∀ᶠ m in atTop, s m * (ρ m)^2 ≤ σ+1 :=
    hScale.eventually_le_const (lt_add_of_pos_right σ zero_lt_one)
  have hδ₂ := pow_pos hδ 2
  filter_upwards [hUpper, hOff, hj, hn.eventually_gt_atTop 1,
    hn.eventually_ge_atTop (a*B/δ^2)] with m hUpperM hOffM hStageM hn₁ hnB
  have hn₀ := zero_lt_one.trans hn₁
  have hClock : K*(n m)^2 ≤ s m :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn₀.le hStageM.1 2) hK.le).trans hOffM.le
  have hSize : (ρ m)^2 * (n m)^2 ≤ B := by
    apply (le_div_iff₀ hK).mpr
    calc
      _ = (K*(n m)^2) * (ρ m)^2 := by ring
      _ ≤ s m * (ρ m)^2 := mul_le_mul_of_nonneg_right hClock (sq_nonneg _)
      _ ≤ σ+1 := hUpperM
  have hProduct : a*(ρ m)^2 * n m ≤ δ^2 := by
    apply (mul_le_mul_iff_right₀ hn₀).mp
    calc
      _ = a * ((ρ m)^2 * (n m)^2) := by ring
      _ ≤ a*B := mul_le_mul_of_nonneg_left hSize ha.le
      _ ≤ _ := by simpa only [mul_comm] using (div_le_iff₀ hδ₂).mp hnB
  have hRoot : Real.sqrt (n m) ≤ n m :=
    (Real.sqrt_le_iff.mpr ⟨hn₀.le, le_self_pow₀ hn₁.le (by decide : 2 ≠ 0)⟩)
  have hPlateau : a*(ρ m)^2 ≤ δ^2*(n m)^(-1/2:ℝ) := by
    rw [show (-1/2:ℝ) = -(1/2:ℝ) by ring, Real.rpow_neg hn₀.le,
      ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.sqrt_pos.2 hn₀)).mpr
      ((mul_le_mul_of_nonneg_left hRoot (mul_nonneg ha.le (sq_nonneg _))).trans hProduct)
  have hCut := newtonColourCut_one δ a (n m) ((ρ m)^2) 0 hδ ha hn₁ (sq_nonneg _) hPlateau
    (by rw [mul_zero]; positivity)
  rw [newtonColourLogFactor, hCut, one_pow]

end QG.Scalar.Fields
