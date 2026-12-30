import QG.ScalarModel.BlackHoles.Cells
import QG.Scalar.Laboratory.Controls.LabFrameOccupation

/-! The forty selected shells give the full energy window and the largest leg bounds. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab ScalarModel.BH
open private labelBand_radius_le from QG.Scalar.Laboratory.Controls.LabFrameOccupation

set_option autoImplicit false

/-- The forty occupied bands fix the energy window up to their widths and
the already bounded energy of all the unlabelled legs. -/
theorem multiplier_window {c : Constants} {j m : ℕ} {k : Shell m} {a : Spins m}
    (hj : 2 ≤ j) (h : multiplier c j k a) :
    baseMass j - 40 * (j : ℝ)^(-3:ℤ) ≤ Body.energy c k ∧
    Body.energy c k ≤ baseMass j + 1 + 40 * (j : ℝ)^(-3:ℤ) ∧
    (∀ i, frequency c (k i) ≤ 140 * carrier j) ∧
    ∃ i, 138 * carrier j ≤ frequency c (k i) := by
  obtain ⟨b, hb, _, hLow, hLowTotal, _, _⟩ := h
  let ε := (j : ℝ)^(-3:ℤ)
  let f (i : Fin m) := frequency c (k i)
  have hBand (l : Fin 40) : -(ε) < f (b l) - bandSlot j l ∧
      f (b l) - bandSlot j l < ε := abs_lt.mp (hb l)
  have hBase : (∑ l : Fin 40, bandSlot j l) = baseMass j := by
    simp only [bandSlot, ← Finset.sum_mul, baseMass]
    congr 1
    norm_num [Fin.sum_univ_succ]
  have hHeadLower : baseMass j - 40 * ε ≤ ∑ l : Fin 40, f (b l) := by
    calc
      _ = ∑ l : Fin 40, (bandSlot j l - ε) := by
        rw [Finset.sum_sub_distrib, hBase]
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun l _ => by linarith only [(hBand l).1]
  have hHeadUpper : (∑ l : Fin 40, f (b l)) ≤ baseMass j + 40 * ε := by
    calc
      _ ≤ ∑ l : Fin 40, (bandSlot j l + ε) :=
        Finset.sum_le_sum fun l _ => by linarith only [(hBand l).2]
      _ = _ := by
        rw [Finset.sum_add_distrib, hBase]
        simp [Finset.sum_const, nsmul_eq_mul]
  have hHeadSum : (∑ i : Fin m, if i ∈ Set.range b then f i else 0) =
      ∑ l : Fin 40, f (b l) := by
    calc
      _ = ∑ i ∈ Finset.univ.map b, f i := by
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp [Set.mem_range]
      _ = _ := Finset.sum_map _ _ _
  have hEnergy : Body.energy c k = (∑ l : Fin 40, f (b l)) +
      ∑ i : Fin m, if i ∉ Set.range b then f i else 0 := by
    rw [← hHeadSum, ← Finset.sum_add_distrib]
    unfold Body.energy
    exact Finset.sum_congr rfl fun i _ => by
      by_cases hi : i ∈ Set.range b <;> simp [hi, f]
  have hLowNonneg : 0 ≤ ∑ i : Fin m, if i ∉ Set.range b then f i else 0 :=
    Finset.sum_nonneg fun i _ =>
      ite_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (k i))) le_rfl
  change (∑ i : Fin m, if i ∉ Set.range b then f i else 0) ≤ 1 at hLowTotal
  have hCarrier := QG.Scalar.Laboratory.one_le_carrier j
  have hWidth : ε ≤ carrier j :=
    (labelBand_radius_le hj).trans ((by norm_num : (1 : ℝ) / 8 ≤ 1).trans hCarrier)
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hEnergy, hHeadLower, hLowNonneg]
  · linarith only [hEnergy, hHeadUpper, hLowTotal]
  · intro i
    change f i ≤ _
    by_cases hi : i ∈ Set.range b
    · obtain ⟨l, rfl⟩ := hi
      have hl : (l.val : ℝ) ≤ 39 := by exact_mod_cast (show l.val ≤ 39 by omega)
      have hSlot : bandSlot j l ≤ 139 * carrier j :=
        mul_le_mul_of_nonneg_right (by linarith only [hl]) (zero_le_one.trans hCarrier)
      linarith only [(hBand l).2, hSlot, hWidth]
    · have hFreq : f i < 1 := hLow i hi
      linarith only [hFreq, hCarrier]
  · refine ⟨b (39 : Fin 40), ?_⟩
    have hSlot : bandSlot j (39 : Fin 40) = 139 * carrier j := by
      unfold bandSlot
      rw [show (39 : Fin 40).val = 39 from rfl]
      norm_num
    change 138 * carrier j ≤ f (b (39 : Fin 40))
    linarith only [(hBand (39 : Fin 40)).1, hSlot, hWidth]

end QG.Scalar.Measurements.Laboratory
