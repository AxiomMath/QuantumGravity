import QG.ScalarModel.BlackHoles.Binding

/-! The actual three-leg marker windows of the two copies are disjoint
across the integer fourth-power scales. -/

noncomputable section

namespace QG.Scalar.Binding

open QG.ScalarModel QG.ScalarModel.BH

private theorem marker_rpow {m : ℝ} (hm : 0 ≤ m) :
    (m ^ 4) ^ (-1 / 2 : ℝ) = 1 / m ^ 2 ∧
      (m ^ 4) ^ (-3 / 4 : ℝ) = 1 / m ^ 3 ∧
      (m ^ 4) ^ (3 / 4 : ℝ) = m ^ 3 := by
  rw [← Real.rpow_natCast m 4, ← Real.rpow_mul hm, ← Real.rpow_mul hm, ← Real.rpow_mul hm]
  norm_num [Real.rpow_neg hm, Real.rpow_natCast, one_div]

theorem marker_ne_zero_iff {m h : ℝ} (hm : 0 < m) (copy : Bool) :
    Body.marker (m ^ 4) copy h ≠ 0 ↔
      |h - 1 / m ^ 2 - (if copy then 1 / (2 * m ^ 3) else 0)| < 1 / (20 * m ^ 3) := by
  rcases marker_rpow hm.le with ⟨h₁, h₂, h₃⟩
  have hc : (if copy then (1 / m ^ 3) / 2 else 0) = if copy then 1 / (2 * m ^ 3) else 0 := by
    cases copy <;> simp [div_eq_mul_inv, mul_comm]
  have bump (u : ℝ) : baseBump u ≠ 0 ↔ |u| < 1 := by
    unfold baseBump
    split_ifs with hu
    · exact iff_of_true (Real.exp_ne_zero _) hu
    · exact iff_of_false (by simp) hu
  unfold Body.marker
  rw [h₁, h₂, h₃, hc, bump, abs_mul, abs_of_pos (show 0 < 20 * m ^ 3 by positivity), mul_comm]
  exact (lt_div_iff₀ (show 0 < 20 * m ^ 3 by positivity)).symm

theorem marker_outer_window {m h : ℝ} (hm : 0 < m) (copy : Bool)
    (hmarker : Body.marker (m ^ 4) copy h ≠ 0) :
    h ∈ Set.Ioo (1 / m ^ 2 - 1 / (20 * m ^ 3)) (1 / m ^ 2 + 11 / (20 * m ^ 3)) := by
  have h := abs_lt.mp ((marker_ne_zero_iff hm copy).mp hmarker)
  have hpos : 0 < 1 / (20 * m ^ 3) := by positivity
  have hs : 1 / (2 * m ^ 3) = 10 * (1 / (20 * m ^ 3)) := by ring
  have ht : 11 / (20 * m ^ 3) = 11 * (1 / (20 * m ^ 3)) := by ring
  rw [ht]
  cases copy <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · constructor <;> linarith
  · rw [hs] at h
    constructor <;> linarith

private theorem next_marker_window {m : ℝ} (hm : 1 ≤ m) :
    1 / (m + 1) ^ 2 + 11 / (20 * (m + 1) ^ 3) <
      1 / m ^ 2 - 1 / (20 * m ^ 3) := by
  have hm₀ : 0 < m := zero_lt_one.trans_le hm
  have hd : 0 < 20 * m ^ 3 * (m + 1) ^ 3 := by positivity
  apply lt_of_mul_lt_mul_right (a := 20 * m ^ 3 * (m + 1) ^ 3) _ hd.le
  have hL : (1 / (m + 1) ^ 2 + 11 / (20 * (m + 1) ^ 3)) * (20 * m ^ 3 * (m + 1) ^ 3)
      = 20 * m ^ 3 * (m + 1) + 11 * m ^ 3 := by
    field_simp [hm₀.ne', (show 0 < m + 1 by positivity).ne']
  have hR : (1 / m ^ 2 - 1 / (20 * m ^ 3)) * (20 * m ^ 3 * (m + 1) ^ 3)
      = (20 * m - 1) * (m + 1) ^ 3 := by
    field_simp [hm₀.ne']
  rw [hL, hR]
  have hdiff : (20 * m - 1) * (m + 1) ^ 3 - (20 * m ^ 3 * (m + 1) + 11 * m ^ 3)
      = 28 * m ^ 3 + 57 * m ^ 2 + 17 * m - 1 := by ring
  apply sub_pos.mp
  rw [hdiff]
  nlinarith [pow_nonneg hm₀.le 3, sq_nonneg m]

theorem marker_separation {m k : ℕ} (hm : 1 ≤ m) (hb : m < k) (copy other : Bool)
    {h h' : ℝ} (hh : Body.marker ((m : ℝ) ^ 4) copy h ≠ 0)
    (hh' : Body.marker ((k : ℝ) ^ 4) other h' ≠ 0) : h' < h := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmk : (m : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_iff.mpr hb
  have hm₀ : 0 < (m : ℝ) := zero_lt_one.trans_le hm'
  have hs : 0 < (m : ℝ) + 1 := by positivity
  have hk₀ : 0 < (k : ℝ) := hs.trans_le hmk
  have h₂ := pow_le_pow_left₀ hs.le hmk 2
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hmk 3) (by norm_num : 0 ≤ (20 : ℝ))
  have hU := add_le_add
    (div_le_div_of_nonneg_left (by norm_num : 0 ≤ (1 : ℝ)) (pow_pos hs 2) h₂)
    (div_le_div_of_nonneg_left (by norm_num : 0 ≤ (11 : ℝ)) (by positivity) h₃)
  exact (marker_outer_window hk₀ other hh').2.trans_le
    (hU.trans (((next_marker_window hm').trans (marker_outer_window hm₀ copy hh).1).le))

theorem marker_copies_disjoint {m h : ℝ} (hm : 0 < m) :
    Body.marker (m ^ 4) false h = 0 ∨ Body.marker (m ^ 4) true h = 0 := by
  by_contra! hboth
  have h₀ := (abs_lt.mp ((marker_ne_zero_iff hm false).mp hboth.1)).2
  have h₁ := (abs_lt.mp ((marker_ne_zero_iff hm true).mp hboth.2)).1
  have hs : 1 / (2 * m ^ 3) = 10 * (1 / (20 * m ^ 3)) := by ring
  have ht : 0 < 1 / (20 * m ^ 3) := by positivity
  simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at h₀
  rw [ite_eq_left rfl, hs] at h₁
  linarith

end QG.Scalar.Binding
