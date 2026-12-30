import QG.Scalar.BlackHoles.Barriers.Apertures.MeshPowerWeights
import QG.Scalar.BlackHoles.Barriers.Apertures.Retained

/-! Integral comparison from the pointwise rational mesh enclosure. -/

noncomputable section

set_option maxRecDepth 1024
open Set MeasureTheory QG.ScalarModel.BH QG.ScalarModel.Null
open scoped ENNReal

namespace QG.Scalar.Barriers.MeshPower

def normalDen : ℕ := 157 * 256 * budgetScale

private theorem normalDen_pos : 0 < normalDen := by decide

private theorem cell_integrand_le (F : Barrier) (s : Species) {k l j : ℕ}
    (hkl : k ≤ l) (hk : s ≠ .scalar → 2 ≤ k) {z : ℝ} (hz : 0 < z)
    (hlo : freq (stride k * j) ≤ z) (hhi : z ≤ freq (stride k * (j+1))) :
    z*(Γ F s l z*thermal z)/(2*Real.pi) ≤
      fraction (cellBudget k j) budgetScale/(157/25) := by
  have hnorm : (157/25 : ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_d2]
  have h₁ : 0 < stride k * (j+1) := Nat.mul_pos (stride_pos k) (Nat.succ_pos j)
  have h0 := power_cap F s hkl hk h₁ hz hlo hhi
  have h := h0.trans (budgetCeil_le _ _ (powerDen_pos k (stride k * j) h₁))
  have hcell : z*(Γ F s l z*thermal z) ≤ fraction (cellBudget k j) budgetScale := h
  exact (div_le_div_of_nonneg_right hcell (by positivity)).trans
    (div_le_div_of_nonneg_left (fraction_nonneg _ _) (by norm_num) hnorm)

private theorem freq_mono : Monotone freq := by
  intro a b hab
  exact div_le_div_of_nonneg_right (by exact_mod_cast hab) (by norm_num)

private def powerDensity (F : Barrier) (s : Species) (l : ℕ) (z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (z*(Γ F s l z*thermal z)/(2*Real.pi))

private theorem cells_integral_le (F : Barrier) (s : Species) {k l : ℕ}
    (hkl : k ≤ l) (hk : s ≠ .scalar → 2 ≤ k) (n : ℕ) :
    (∫⁻ z in Ioc 0 (freq (stride k * n)), powerDensity F s l z) ≤
      ENNReal.ofReal (fraction (25 * sumBudget k n) normalDen) := by
  induction n with
  | zero => simp [sumBudget, freq, fraction]
  | succ j ih =>
      let a := freq (stride k * j)
      let b := freq (stride k * (j+1))
      let C := fraction (cellBudget k j) budgetScale/(157/25)
      have ha : 0 ≤ a := by unfold a freq; positivity
      have hab : a ≤ b := freq_mono (Nat.mul_le_mul_left _ (Nat.le_succ _))
      have hC : 0 ≤ C := div_nonneg (fraction_nonneg _ _) (by norm_num)
      have hcell : (∫⁻ z in Ioc a b, powerDensity F s l z) ≤
          ENNReal.ofReal (fraction (25 * (stride k * cellBudget k j)) normalDen) := by
        calc
          _ ≤ ∫⁻ _ in Ioc a b, ENNReal.ofReal C := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem (μ := volume)
              (measurableSet_Ioc (a := a) (b := b))] with z hz
            exact ENNReal.ofReal_le_ofReal
              (cell_integrand_le F s hkl hk (ha.trans_lt hz.1) hz.1.le hz.2)
          _ = _ := by
            rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul hC]
            congr 1
            unfold C a b freq fraction normalDen
            push_cast
            norm_num [budgetScale]
            ring
      change (∫⁻ z in Ioc 0 b, powerDensity F s l z) ≤ _
      rw [← Ioc_union_Ioc_eq_Ioc ha hab, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
      refine (add_le_add ih hcell).trans_eq ?_
      rw [← ENNReal.ofReal_add (fraction_nonneg _ _) (fraction_nonneg _ _)]
      congr 1
      simp only [sumBudget, Nat.mul_add, fraction, Nat.cast_add, add_div]

def rowQuota : ℕ → ℕ
  | 0 => 313710312317
  | 1 => 31381597275
  | 2 => 6595474616
  | 3 => 164875280
  | _ => 3862800

def group (l : ℕ) : ℕ := min l 4

private theorem terminal_freq (k : ℕ) : freq (stride k * (384 / stride k)) = 3/2 := by
  have h : stride k * (384 / stride k) = 384 := by
    unfold stride
    split <;> decide
  rw [h]
  norm_num [freq]

private theorem row_le (F : Barrier) (s : Species) (l : ℕ) (hl : start s ≤ l)
    (hBudget : ∀ k ≤ 4, sumBudget k (384 / stride k) ≤ rowQuota k) :
    retainedRow F (fun z r => z*r) s l ≤
      ENNReal.ofReal (fraction (25 * rowQuota (group l)) normalDen) := by
  have hkl : group l ≤ l := min_le_left _ _
  have hk (hs : s ≠ .scalar) : 2 ≤ group l := by
    have h : 2 ≤ l := by simpa [start, hs] using hl
    exact le_min h (by decide)
  have h := cells_integral_le F s hkl hk (384 / stride (group l))
  rw [terminal_freq] at h
  calc
    _ ≤ ∫⁻ z in Ioc 0 (3/2 : ℝ), powerDensity F s l z :=
      lintegral_mono_set (Ioc_subset_Ioc_left (finiteBandCut_pos l).le)
    _ ≤ _ := h.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.mul_le_mul_left 25 (hBudget (group l) (min_le_right _ _)))
      (Nat.cast_nonneg _)))

def sectorQuota (s : Species) : ℕ :=
  ∑ l ∈ Finset.Icc (start s) 6, (2*l+1) * rowQuota (group l)

private theorem sector_le (F : Barrier) (s : Species)
    (hBudget : ∀ k ≤ 4, sumBudget k (384 / stride k) ≤ rowQuota k) :
    retainedSector F (fun z r => z*r) s ≤ ENNReal.ofReal (fraction (25 * sectorQuota s) normalDen) := by
  unfold retainedSector sectorQuota
  calc
    _ ≤ ∑ l ∈ Finset.Icc (start s) 6, ((2*l+1 : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (fraction (25 * rowQuota (group l)) normalDen) := by
      apply Finset.sum_le_sum
      intro l hl
      exact mul_le_mul' le_rfl (row_le F s l (Finset.mem_Icc.mp hl).1 hBudget)
    _ = ∑ l ∈ Finset.Icc (start s) 6,
        ENNReal.ofReal (fraction (25 * ((2*l+1) * rowQuota (group l))) normalDen) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      simp only [fraction, Nat.cast_mul, Nat.cast_ofNat]
      ring
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => fraction_nonneg _ _)]
      congr 1
      simp only [fraction, Nat.cast_mul, Nat.cast_sum, ← Finset.mul_sum, ← Finset.sum_div]

theorem retainedAlpha_le_of_checks (F : Barrier)
    (hBudget : ∀ k ≤ 4, sumBudget k (384 / stride k) ≤ rowQuota k) :
    retainedAlpha F ≤ fraction (25 * 510632021462) normalDen := by
  have h := add_le_add (sector_le F .scalar hBudget)
    (mul_le_mul' (show (2 : ℝ≥0∞) ≤ 2 from le_rfl) (sector_le F .odd hBudget))
  change retainedRate F (fun z r => z*r) ≤ _ at h
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_add (fraction_nonneg _ _) (mul_nonneg (by norm_num) (fraction_nonneg _ _))] at h
  have he : sectorQuota .scalar + 2 * sectorQuota .odd = 510632021462 := by decide +kernel
  have hs : fraction (25 * sectorQuota .scalar) normalDen +
      2 * fraction (25 * sectorQuota .odd) normalDen = fraction (25 * 510632021462) normalDen := by
    rw [← he]
    simp only [fraction, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    ring
  rw [hs] at h
  simpa only [retainedAlpha, ENNReal.toReal_ofReal (fraction_nonneg _ _)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

end QG.Scalar.Barriers.MeshPower
