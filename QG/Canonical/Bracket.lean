import QG.Canonical.Confidence

/-! Volume III · Bracket the whole band at each scheduled passage. -/

open QG.ScalarModel

namespace QG.Canonical.Timing

noncomputable def reading (S : ℝ) (n : ℕ) (q : ℝ) : ℝ :=
  S * (q / (n : ℝ) ^ 12 - 1 / 2)

theorem reading_error_of_mem_confidence {S : ℝ} {n : ℕ} {a q : ℝ}
    (hS : 0 < S) (hn : 0 < n) (hq : q ∈ confidence S n a) :
    |reading S n q - a| ≤ 2 * S / (n : ℝ) ^ 4 := by
  let scale : ℝ := (n : ℝ) ^ 4
  let measured := scale * (q / (n : ℝ) ^ 12 - 1 / 2)
  let expected := scale * (a / S)
  have n_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have scale_pos : 0 < scale := pow_pos n_pos _
  change |⌊measured⌋ - ⌊expected⌋| ≤ (1 : ℤ) at hq
  have floors : |(⌊measured⌋ : ℝ) - (⌊expected⌋ : ℝ)| ≤ (1 : ℝ) := by
    exact_mod_cast hq
  obtain ⟨floorLower, floorUpper⟩ := abs_le.mp floors
  have measuredLower := Int.floor_le measured
  have measuredUpper := Int.lt_floor_add_one measured
  have expectedLower := Int.floor_le expected
  have expectedUpper := Int.lt_floor_add_one expected
  have error : |measured - expected| ≤ 2 := by
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have rescale : reading S n q - a = (S / scale) * (measured - expected) := by
    have cancel : S * (a / S) = a := by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hS.ne']
    dsimp only [reading, measured, expected]
    rw [← mul_sub, ← mul_assoc, div_mul_cancel₀ _ scale_pos.ne']
    simp only [mul_sub, cancel]
  calc
    _ = (S / scale) * |measured - expected| := by
      rw [rescale, abs_mul, abs_of_pos (div_pos hS scale_pos)]
    _ ≤ (S / scale) * 2 := mul_le_mul_of_nonneg_left error (div_pos hS scale_pos).le
    _ = _ := by dsimp [scale]; ring

def Bracket (S : ℝ) (n : ℕ) (δ center l r : ℝ) : Prop :=
  center - δ * Lab.window S n ≤ l ∧
    l + 2 * S / (n : ℝ) ^ 4 < center ∧
    center < r - 2 * S / (n : ℝ) ^ 4 ∧
    r ≤ center + δ * Lab.window S n

theorem Bracket.opposite_readings {S : ℝ} {n : ℕ} {δ center l r q₀ q₁ : ℝ}
    (h : Bracket S n δ center l r) (hS : 0 < S) (hn : 0 < n)
    (hq₀ : q₀ ∈ confidence S n l) (hq₁ : q₁ ∈ confidence S n r) :
    reading S n q₀ < center ∧ center < reading S n q₁ := by
  have leftError := (abs_le.mp (reading_error_of_mem_confidence hS hn hq₀)).2
  have rightError := (abs_le.mp (reading_error_of_mem_confidence hS hn hq₁)).1
  exact ⟨by linarith [h.2.1], by linarith [h.2.2.1]⟩

theorem Bracket.existsUnique_crossing {S : ℝ} {n : ℕ} {δ center l r q₀ q₁ : ℝ}
    (h : Bracket S n δ center l r) (hS : 0 < S) (hn : 0 < n)
    (hq₀ : q₀ ∈ confidence S n l) (hq₁ : q₁ ∈ confidence S n r)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc l r)) (hi : StrictMonoOn f (Set.Icc l r))
    (left : f l = reading S n q₀) (right : f r = reading S n q₁) :
    ∃! a, a ∈ Set.Icc l r ∧ f a = center := by
  have error_nonneg : 0 ≤ 2 * S / (n : ℝ) ^ 4 := by positivity
  have hlr : l ≤ r := by linarith [h.2.1, h.2.2.1]
  obtain ⟨below, above⟩ := h.opposite_readings hS hn hq₀ hq₁
  have between : center ∈ Set.Icc (f l) (f r) := by
    rw [left, right]
    exact ⟨below.le, above.le⟩
  obtain ⟨a, ha, hfa⟩ := intermediate_value_Icc hlr hf between
  exact ⟨a, ⟨ha, hfa⟩, fun b hb => hi.injOn hb.1 ha (hb.2.trans hfa.symm)⟩

theorem Bracket.time_error {S : ℝ} {n : ℕ} {δ center l r a : ℝ}
    (h : Bracket S n δ center l r) (ha : a ∈ Set.Icc l r) :
    |a - center| ≤ δ * Lab.window S n :=
  abs_le.mpr ⟨by linarith [h.1, ha.1], by linarith [h.2.2.2, ha.2]⟩

end QG.Canonical.Timing
