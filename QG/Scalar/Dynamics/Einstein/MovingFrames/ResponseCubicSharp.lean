import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseCubic

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- Estimates at signed increments recover both coefficients of a curve
whose cubic remainder has a fixed polynomial loss. -/
theorem ResponseCubic.sharp {H : Hilbert} {s : ResponseScale}
    {F : ℕ → ℝ → H.E} {d e : ℕ → H.E} (h : ResponseCubic s F d e)
    (hDiff : ∀ k : ℕ, 1 ≤ k → ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      let a := ((s.L n)^k)⁻¹
      let δ := fun t => F n t - F n 0
      ‖δ a‖ ≤ (s.L n)^ε * (a * s.R n) ∧
      ‖δ (-a)‖ ≤ (s.L n)^ε * (a * s.R n) ∧
      ‖δ a + δ (-a)‖ ≤ (s.L n)^ε * (a * s.R n)^2) :
    (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ‖d n‖ ≤ (s.L n)^ε * s.R n) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ‖e n‖ ≤ (s.L n)^ε * (s.R n * s.R n)) := by
  obtain ⟨j, hCubic⟩ := h
  let k := j + 1
  have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le j)
  have hSharp : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ‖d n‖ ≤ (s.L n)^ε * s.R n ∧ ‖e n‖ ≤ (s.L n)^ε * (s.R n * s.R n) := by
    intro ε hε
    have hGrowth := ((tendsto_rpow_atTop (half_pos hε)).comp s.large).eventually_ge_atTop 2
    filter_upwards [hCubic, hDiff k hk (ε / 2) (half_pos hε),
      s.large.eventually_ge_atTop 2, s.range, hGrowth] with n hCn hDn hLarge hRange hW
    let a := ((s.L n)^k)⁻¹
    let δ (t : ℝ) := F n t - F n 0
    let r (t : ℝ) := δ t - t • d n - (t^2 / 2 : ℝ) • e n
    let w := (s.L n)^(ε / 2)
    change 2 ≤ w at hW
    change ‖δ a‖ ≤ w * (a * s.R n) ∧ ‖δ (-a)‖ ≤ w * (a * s.R n) ∧
      ‖δ a + δ (-a)‖ ≤ w * (a * s.R n)^2 at hDn
    obtain ⟨hPos, hNeg, hSum⟩ := hDn
    have hL₁ := (by norm_num : (1 : ℝ) ≤ 2).trans hLarge
    have hL₀ := zero_lt_one.trans_le hL₁
    have ha : 0 < a := inv_pos.mpr (pow_pos hL₀ _)
    have hWindow : a ≤ (s.L n)⁻¹ := by
      apply (inv_le_inv₀ (pow_pos hL₀ k) hL₀).2
      simpa only [pow_one] using pow_le_pow_right₀ hL₁ hk
    have haOne := hWindow.trans ((inv_le_one₀ hL₀).2 hL₁)
    have hCubicScale : 2 * ((s.L n)^j * a) ≤ 1 := by
      have hCancel : (s.L n)^j * a = (s.L n)⁻¹ := by
        dsimp only [a, k]
        rw [pow_succ]
        field_simp
      rw [hCancel, ← div_eq_mul_inv]
      exact (div_le_one hL₀).2 hLarge
    have hCubicBudget : (s.L n)^j * a^3 ≤ a^2 / 2 := by
      calc
        _ = (2 * ((s.L n)^j * a)) * (a^2 / 2) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) hCubicScale
    have hRPos : ‖r a‖ ≤ a^2 / 2 := by
      have hp := hCn a (by simpa only [abs_of_pos ha] using hWindow)
      exact (by simpa only [r, δ, abs_of_pos ha] using hp :
        ‖r a‖ ≤ (s.L n)^j * a^3).trans hCubicBudget
    have hRNeg : ‖r (-a)‖ ≤ a^2 / 2 := by
      have hm := hCn (-a) (by simpa only [abs_neg, abs_of_pos ha] using hWindow)
      exact (by simpa only [r, δ, abs_neg, abs_of_pos ha] using hm :
        ‖r (-a)‖ ≤ (s.L n)^j * a^3).trans hCubicBudget
    have hOdd : δ a - δ (-a) - (r a - r (-a)) = (2*a) • d n := by
      dsimp only [r]
      rw [neg_smul, neg_sq]
      module
    have hEven : δ a + δ (-a) - (r a + r (-a)) = (a^2) • e n := by
      dsimp only [r]
      rw [neg_smul, neg_sq]
      module
    have hSmallD : a^2 ≤ (2*a) * s.R n := by
      calc
        _ ≤ a := by
          rw [pow_two]
          exact mul_le_of_le_one_right ha.le haOne
        _ ≤ 2*a := by linarith [ha.le]
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hRange.1
    have hSmallE : a^2 ≤ a^2 * (s.R n * s.R n) :=
      le_mul_of_one_le_right (sq_nonneg _) (one_le_mul_of_one_le_of_one_le hRange.1 hRange.1)
    have hOddBound : ‖(2*a) • d n‖ ≤ (2*a) * ((w+1) * s.R n) := by
      rw [← hOdd]
      calc
        _ ≤ (‖δ a‖ + ‖δ (-a)‖) + (‖r a‖ + ‖r (-a)‖) :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
        _ ≤ (w * (a * s.R n) + w * (a * s.R n)) + (a^2 / 2 + a^2 / 2) :=
          add_le_add (add_le_add hPos hNeg) (add_le_add hRPos hRNeg)
        _ ≤ (2*a) * (w * s.R n) + (2*a) * s.R n := by
          rw [show a^2 / 2 + a^2 / 2 = a^2 by ring]
          exact (add_le_add le_rfl hSmallD).trans_eq (by ring)
        _ = _ := by ring
    have hEvenBound : ‖(a^2) • e n‖ ≤ a^2 * ((w+1) * (s.R n * s.R n)) := by
      rw [← hEven]
      calc
        _ ≤ ‖δ a + δ (-a)‖ + (‖r a‖ + ‖r (-a)‖) :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
        _ ≤ w * (a * s.R n)^2 + (a^2 / 2 + a^2 / 2) :=
          add_le_add hSum (add_le_add hRPos hRNeg)
        _ ≤ w * (a * s.R n)^2 + a^2 * (s.R n * s.R n) := by
          rw [show a^2 / 2 + a^2 / 2 = a^2 by ring]
          exact add_le_add le_rfl hSmallE
        _ = _ := by ring
    have hD : ‖d n‖ ≤ (w+1) * s.R n := by
      have hTwoA : 0 < 2*a := mul_pos two_pos ha
      apply (mul_le_mul_iff_right₀ hTwoA).mp
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hTwoA] using hOddBound
    have hE : ‖e n‖ ≤ (w+1) * (s.R n * s.R n) := by
      have hSqA : 0 < a^2 := pow_pos ha _
      apply (mul_le_mul_iff_right₀ hSqA).mp
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hSqA] using hEvenBound
    have hLoss : w+1 ≤ (s.L n)^ε := by
      calc
        _ ≤ 2*w := by linarith
        _ ≤ w*w := mul_le_mul_of_nonneg_right hW (by positivity)
        _ = _ := by
          dsimp only [w]
          rw [← Real.rpow_add hL₀, add_halves]
    exact ⟨hD.trans (mul_le_mul_of_nonneg_right hLoss (zero_le_one.trans hRange.1)),
      hE.trans (mul_le_mul_of_nonneg_right hLoss (mul_nonneg
        (zero_le_one.trans hRange.1) (zero_le_one.trans hRange.1)))⟩
  exact ⟨fun ε hε => (hSharp ε hε).mono fun _ hn => hn.1,
    fun ε hε => (hSharp ε hε).mono fun _ hn => hn.2⟩

end QG.Scalar.Fields
