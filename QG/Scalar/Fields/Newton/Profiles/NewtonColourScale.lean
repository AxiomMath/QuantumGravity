import QG.Scalar.Integration.LocalTests.RegisteredColourSeries

/-! High-energy scale bounds for the registered colour rows. -/

noncomputable section

open Filter
open scoped Nat

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Recognition
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries (subtractedIndices)
open private dyadEnd from QG.Scalar.Integration.LocalTests.RegisteredColourSeries
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false

/-- At high energy, meeting rows have large indices and the subtracted rows
lie under the exponential cutoff and have uniformly small error. -/
theorem newton_colour_scale (c : Constants) (first k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℝ in atTop, 0 < d ∧ 1 ≤ ε * d ∧
      (∀ i : ℕ, d / 256 ≤ c.mass * (10 ^ 5 * r i) → k ≤ i) ∧
      ∀ j ∈ subtractedIndices c first (4 * d), d / 4 ≤ 4 * (c.mass * r j) →
        k ≤ j ∧ c.mass * (16 * r j) ≤ 512 * d := by
  have hm := mass_pos c
  have hr {i j : ℕ} (h : i ≤ j) : r i ≤ r j := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_gt_atTop (256 * (c.mass * (10 ^ 5 * r k))),
    eventually_gt_atTop (16 * (c.mass * r k)),
    eventually_ge_atTop (c.mass / 16),
    eventually_ge_atTop (1 / ε)] with d hd hCommon hSubtracted hMass hError
  refine ⟨hd, (div_le_iff₀ hε).mp hError |>.trans_eq (mul_comm _ _), ?_, ?_⟩
  · intro i hi
    by_contra! hik
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hr hik.le) (by norm_num : (0 : ℝ) ≤ 10 ^ 5)) hm.le
    linarith only [hCommon, hi, h]
  · intro j hj hMeet
    have hk : k ≤ j := by
      by_contra! hjk
      have h := mul_le_mul_of_nonneg_left (hr hjk.le) hm.le
      linarith only [hSubtracted, hMeet, h]
    have hCutoff : c.mass * (16 * r j) ≤ 512 * d := by
      let a := 16 * d / c.mass
      have ha : 0 < a := div_pos (by positivity) hm
      have ha₁ : 1 ≤ a := (le_div_iff₀ hm).mpr (by linarith only [hMass])
      have hj' : j ≤ Nat.log 2 ⌈a⌉₊ := by
        have hEnd := (Finset.mem_Ico.mp hj).2
        change j < (Nat.log 2 ⌈4 * (4 * d) / c.mass⌉₊).succ at hEnd
        simpa only [Nat.lt_succ_iff, ← mul_assoc, show (4 : ℝ) * 4 = 16 by norm_num, a] using hEnd
      have hCeil : ⌈a⌉₊ ≠ 0 := by
        intro h
        have hle := Nat.le_ceil a
        simp [h, not_le_of_gt ha] at hle
      have hLog : r (Nat.log 2 ⌈a⌉₊) ≤ (⌈a⌉₊ : ℝ) := by
        unfold r
        exact_mod_cast Nat.pow_log_le_self 2 hCeil
      have hScale : r j ≤ 2 * a := by
        have h := (hr hj').trans (hLog.trans (Nat.ceil_lt_add_one ha.le).le)
        linarith only [h, ha₁]
      have h := (le_div_iff₀ hm).mp (show r j ≤ 32 * d / c.mass by
        calc
          r j ≤ 2 * a := hScale
          _ = 32 * d / c.mass := by dsimp [a]; ring)
      linarith only [h]
    exact ⟨hk, hCutoff⟩

end QG.Scalar.Fields
