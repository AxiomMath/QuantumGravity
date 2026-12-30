import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling
import QG.Scalar.BlackHoles.Binding.MovingFibres.HardFibreProduct

/-! Uniform physical support margins for the full admitted cell domain. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct

namespace QG.Scalar.Binding.MovingCellGeometry

open private mid_pos from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling

private theorem sharp_midpoint {a : Cell} (ha : 10 ≤ a.scaleIndex) :
    (9 / 10 : ℝ) ^ 4 * a.scale ≤ a.mid ∧ a.mid ≤ (11 / 10 : ℝ) ^ 4 * a.scale := by
  have hi : (10 : ℝ) ≤ a.scaleIndex := by exact_mod_cast ha
  have hh := MovingFilling.midpoint_rounding a (show 0 < a.scaleIndex by omega)
  have hhalf : (9 / 10 : ℝ) * a.scaleIndex ≤ a.mid ^ (1 / 4 : ℝ) := by
    linarith only [hi, hh.1]
  have htwo : a.mid ^ (1 / 4 : ℝ) ≤ (11 / 10 : ℝ) * a.scaleIndex := by
    linarith only [hi, hh.2]
  have hm : (a.mid ^ (1 / 4 : ℝ)) ^ 4 = a.mid := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mid_pos a).le]
    norm_num
  constructor
  · have h := pow_le_pow_left₀ (by positivity) hhalf 4
    rwa [mul_pow, hm] at h
  · have h := pow_le_pow_left₀ (Real.rpow_nonneg (mid_pos a).le _) htwo 4
    rwa [mul_pow, hm] at h

private theorem scale_ge {a : Cell} (ha : 10 ≤ a.scaleIndex) : (10000 : ℝ) ≤ a.scale := by
  have hi : (10 : ℝ) ≤ a.scaleIndex := by exact_mod_cast ha
  change (10000 : ℝ) ≤ (a.scaleIndex : ℝ) ^ 4
  simpa only [show (10 : ℝ) ^ 4 = 10000 by norm_num] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hi 4

/-- The admitted hard total is uniformly inside the window where normalized
legs of size 10% to 15% lie in the physical hard band. -/
theorem hardTotal_relative {a : Cell} {first : ℕ} {d : ℝ} {P : Space3}
    (ha : 10 ≤ a.scaleIndex) (h : a.fibreDomain first d P) :
    a.scale / 2 < d ∧ d < 2 * a.scale := by
  have hr : 1 ≤ r a.dyad := one_le_pow₀ (by norm_num)
  have herr₁ := Real.rpow_le_one_of_one_le_of_nonpos hr (show (-1 / 4 : ℝ) ≤ 0 by norm_num)
  have herr₂ := Real.rpow_le_one_of_one_le_of_nonpos hr (show (-2 : ℝ) ≤ 0 by norm_num)
  have hd := abs_le.mp h.2.2.2.1
  obtain ⟨hm₀, hm₁⟩ := sharp_midpoint ha
  constructor <;> linarith [scale_ge ha]

/-- Every normalized hard leg in the stated interval lies strictly in the
frozen hard band and outside the low band, uniformly on the full cell domain. -/
theorem hardLeg_bands {a : Cell} {first : ℕ} {d : ℝ} {P : Space3} {ω : ℝ}
    (ha : 10 ≤ a.scaleIndex) (h : a.fibreDomain first d P)
    (hω : ω / d ∈ Set.Ioo (1 / 10 : ℝ) (15 / 100)) :
    ω ∈ Body.hardBand a.scale ∧ ω ∉ Body.low a.scale := by
  have hs := scale_ge ha
  obtain ⟨hd₀, hd₁⟩ := hardTotal_relative ha h
  have hd : 0 < d := by linarith
  have hw₀ := (lt_div_iff₀ hd).mp hω.1
  have hw₁ := (div_lt_iff₀ hd).mp hω.2
  have hlo : a.scale / 25 < ω := by linarith
  have hup : ω < a.scale / 3 := by linarith
  refine ⟨⟨hlo, hup⟩, ?_⟩
  intro hl
  exact (not_le_of_gt (show 1 < ω by linarith)) (hl.2.trans
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)))

/-- At every selected scale the hard frequency interval is disjoint from the low band. -/
theorem hardBand_disjoint_low {a : Cell} (ha : 10 ≤ a.scaleIndex) :
    Disjoint (Body.hardBand a.scale) (Body.low a.scale) := by
  apply Set.disjoint_left.mpr
  intro ω hw hl
  have hs := scale_ge ha
  have hone : a.scale ^ (-3 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  exact (not_le_of_gt (show 1 < ω by linarith only [hw.1, hs])) (hl.2.trans hone)

private theorem scale_le_dyad {a : Cell} (ha : 10 ≤ a.scaleIndex) :
    a.scale ≤ 4 * r a.dyad := by
  have hmid : a.mid ≤ 21 * r a.dyad / 10 := by
    have hedge (i : ℕ) : edge a i ≤ 21 * r a.dyad / 10 := min_le_left _ _
    unfold Cell.mid
    linarith only [hedge a.index, hedge (a.index + 1)]
  have hlo := (sharp_midpoint ha).1
  linarith [scale_ge ha]

/-- One scale-index floor covers the whole filling support, for every
cell and every admitted independent hard total and centre momentum. -/
theorem uniform_recoil_floor {C τ : ℝ} (hC : 0 < C) (hτ : τ ≤ 1 / 2048) :
    ∃ first : ℕ, 10 ≤ first ∧ ∀ a : Cell, first ≤ a.scaleIndex →
      C * a.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.dyad / 2000 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (8000 * C)
  refine ⟨max 10 N, le_max_left _ _, fun a ha => ?_⟩
  have h₁ := (le_max_left 10 N).trans ha
  have hi : (N : ℝ) ≤ a.scaleIndex := by exact_mod_cast (le_max_right 10 N).trans ha
  have hm : (1 : ℝ) ≤ a.scaleIndex := by
    exact_mod_cast (show 1 ≤ a.scaleIndex by omega)
  have hpow : (a.scaleIndex : ℝ) ≤ a.scale := by
    change (a.scaleIndex : ℝ) ≤ (a.scaleIndex : ℝ) ^ 4
    simpa only [pow_one] using pow_le_pow_right₀ hm (show 1 ≤ (4 : ℕ) by decide)
  have hbound := scale_le_dyad h₁
  have hone : a.scale ^ (-1 + 2 * τ : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [scale_ge h₁]) (by linarith)
  have hh := mul_le_mul_of_nonneg_left hone hC.le
  linarith

end QG.Scalar.Binding.MovingCellGeometry
