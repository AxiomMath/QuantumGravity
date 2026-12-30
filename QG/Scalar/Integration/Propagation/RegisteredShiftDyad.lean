import QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells

/-! A uniform old-row dyad for energy windows proportional to the
ordinary scale raised to the retained power. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredShift

open ScalarModel.BH
open Fields (ResponseRetainedRow)

set_option autoImplicit false

/-- One threshold covers the ordinary scale and every shell in the
proportional energy interval, with the first old-row index fixed at zero. -/
theorem exists_vacancy_dyad {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C₀ ≥ (1 : ℝ), ∀ C ≥ C₀, ∀ j : ℕ, ∃ i : ResponseRetainedRow,
      i.1 = 0 ∧ i.2.1 = j ∧
      ((2 : ℝ)^i.2.2 / C ≤ r j ^ (5/3 : ℝ)) ∧
      r j ^ (5/3 : ℝ) ≤ C * (2 : ℝ)^i.2.2 ∧
      ∀ E ∈ Set.Icc (a * r j ^ (5/3 : ℝ)) (b * r j ^ (5/3 : ℝ)),
        E ∈ Set.Icc ((2 : ℝ)^i.2.2 / C) (C * (2 : ℝ)^i.2.2) := by
  let C₀ := max 2 (max a⁻¹ (2 * b))
  have hBase : (2 : ℝ) ≤ C₀ := le_max_left _ _
  have hOne : (1 : ℝ) ≤ 2 := by norm_num
  refine ⟨C₀, hOne.trans hBase, ?_⟩
  intro C hC j
  have hTwo := hBase.trans hC
  have hInv : a⁻¹ ≤ C := ((le_max_left _ _).trans (le_max_right (2 : ℝ) _)).trans hC
  have hDouble : 2 * b ≤ C := ((le_max_right _ _).trans (le_max_right (2 : ℝ) _)).trans hC
  have hCpos : 0 < C := zero_lt_one.trans_le (hOne.trans hTwo)
  let R := r j ^ (5/3 : ℝ)
  have hR : 0 < R := Real.rpow_pos_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _) _
  obtain ⟨l, hl⟩ := exists_mem_Ico_zpow hR (by norm_num : (1 : ℝ) < 2)
  let d := (2 : ℝ)^l
  have hd : 0 < d := zpow_pos (by norm_num) _
  have hLow : d ≤ R := hl.1
  have hHigh : R < 2 * d := calc
    R < (2 : ℝ)^(l + 1) := hl.2
    _ = 2 * d := by rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
  refine ⟨(0, j, l), rfl, rfl, (div_le_self hd.le (hOne.trans hTwo)).trans hLow,
    hHigh.le.trans (mul_le_mul_of_nonneg_right hTwo hd.le), ?_⟩
  intro E hE
  have haC : 1 ≤ a * C := by
    have h := mul_le_mul_of_nonneg_left hInv ha.le
    rwa [mul_inv_cancel₀ ha.ne'] at h
  constructor
  · refine ((div_le_iff₀ hCpos).mpr ?_).trans hE.1
    calc
      d ≤ R := hLow
      _ = 1 * R := (one_mul _).symm
      _ ≤ (a * C) * R := mul_le_mul_of_nonneg_right haC hR.le
      _ = (a * R) * C := mul_right_comm _ _ _
  · calc
      E ≤ b * R := hE.2
      _ ≤ b * (2 * d) := mul_le_mul_of_nonneg_left hHigh.le hb.le
      _ = (2 * b) * d := by ring
      _ ≤ C * d := mul_le_mul_of_nonneg_right hDouble hd.le

end QG.Scalar.Integration.RegisteredShift
