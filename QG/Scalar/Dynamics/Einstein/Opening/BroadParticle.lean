import QG.Scalar.Dynamics.Einstein.MarkedWords.ParticleTransfer

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields

set_option autoImplicit false

/-- Above a threshold with subpower reciprocal, the unit-scale particle
comparison gives a subpower price at the opening strength. -/
theorem particle_broad {c : Constants} {x : Realized c} (F : Factors x) (S : Sectors x.H)
    {L b r A : ℕ → ℝ} {y grad : ℕ → Amp} {a : ℕ → ℝ} {u : ℕ → x.H.E}
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hr : ∀ᶠ n in atTop, 0 < r n) (hSlow : subpower atTop L (fun n => (r n)⁻¹) 0)
    (hA : subpower atTop L A 0)
    (h : ∀ᶠ n in atTop, r n < b n → ParticleColumn F S (L n) 1 (y n) (grad n) (a n) (u n) (A n)) :
    ∃ B, subpower atTop L B 0 ∧ ∀ᶠ n in atTop, r n < b n →
      ParticleColumn F S (L n) (b n) (y n) (grad n) (a n) (u n) (B n) := by
  let B (n : ℕ) := if r n < b n then A n / b n else 0
  refine ⟨B, ?_, ?_⟩
  · intro ε hε
    filter_upwards [hL.eventually_gt_atTop (0 : ℝ), hr,
      hA (ε/2) (half_pos hε), hSlow (ε/2) (half_pos hε)] with n hLn hrn hAn hRn
    by_cases hBroad : r n < b n
    · have hb₀ := hrn.trans hBroad
      simp only [B, ite_eq_left hBroad, abs_div, abs_of_pos hb₀, zero_add]
      simp only [zero_add] at hAn hRn
      calc
        _ ≤ |A n| / r n := div_le_div_of_nonneg_left (abs_nonneg _) hrn hBroad.le
        _ = |A n| * |(r n)⁻¹| := by rw [abs_of_pos (inv_pos.mpr hrn), div_eq_mul_inv]
        _ ≤ L n ^ (ε/2) * L n ^ (ε/2) :=
          mul_le_mul hAn hRn (abs_nonneg _) (Real.rpow_nonneg hLn.le _)
        _ = _ := by rw [← Real.rpow_add hLn, add_halves]
    · simpa only [B, ite_eq_right hBroad, abs_zero] using Real.rpow_nonneg hLn.le (0 + ε)
  · filter_upwards [h, hr, hb.eventually (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))]
      with n hn hrn hbn
    intro hBroad
    obtain ⟨hY, hAmp, hGrad, hSize, ⟨z, hz, hzN⟩, hClock⟩ := hn hBroad
    have hb₀ := hrn.trans hBroad
    have hA₀ := (norm_nonneg z).trans hzN
    have hB : B n = A n / b n := ite_eq_left hBroad
    have hScale : B n * b n = A n := by rw [hB, div_mul_cancel₀ _ hb₀.ne']
    have hGraph : A n ≤ B n := by
      rw [hB, le_div_iff₀ hb₀]
      exact mul_le_of_le_one_right hA₀ hbn.le
    refine ⟨hY, hAmp, hGrad, ?_, ⟨z, hz, hzN.trans hGraph⟩, ?_⟩
    · rw [hScale]
      simpa only [mul_one] using hSize
    · rw [hScale]
      simpa only [mul_one] using hClock

end QG.Scalar.Dynamics.Einstein
