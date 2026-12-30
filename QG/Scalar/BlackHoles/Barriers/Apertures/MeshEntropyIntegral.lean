import QG.Scalar.BlackHoles.Barriers.Apertures.MeshEntropyWeights
import QG.Scalar.BlackHoles.Barriers.Apertures.MeshPowerIntegral
import QG.Scalar.BlackHoles.Barriers.Apertures.RetainedPartitions

/-! Sum rational entropy enclosures over the existing retained mode partition. -/

noncomputable section

set_option maxRecDepth 10000
open Set MeasureTheory QG.ScalarModel.BH QG.ScalarModel.Null
open scoped ENNReal

namespace QG.Scalar.Barriers.MeshEntropy

open MeshPower (fraction fraction_nonneg freq group normalDen budgetScale stride stride_pos)

private theorem freq_mono : Monotone freq := by
  intro a b hab
  exact div_le_div_of_nonneg_right (by exact_mod_cast hab) (by norm_num)

private theorem finiteBandCut_le_mesh (l : ℕ) : finiteBandCut l ≤ freq 1 := by
  unfold finiteBandCut
  split_ifs <;> norm_num [freq]

private def gridEdge (k j : ℕ) : ℝ := freq (stride k * j)

private theorem gridEdge_mono (k : ℕ) : Monotone (gridEdge k) :=
  fun _ _ h => freq_mono (Nat.mul_le_mul_left _ h)

private theorem cut_le_gridEdge_succ (k l j : ℕ) :
    finiteBandCut l ≤ gridEdge k (j+1) :=
  (finiteBandCut_le_mesh l).trans (freq_mono (Nat.mul_pos (stride_pos k) (Nat.succ_pos j)))

private theorem grid_terminal (k : ℕ) : gridEdge k (384 / stride k) = 3/2 := by
  have h : stride k * (384 / stride k) = 384 := by
    unfold stride
    split <;> decide
  unfold gridEdge
  rw [h]
  norm_num [freq]

private def rowPartition (k l : ℕ) : ThermalPartition (finiteBandCut l) (3/2) where
  cells := 384 / stride k
  edge j := max (finiteBandCut l) (gridEdge k j)
  left_eq := by
    have h := (finiteBandCut_pos l).le
    simp [gridEdge, freq, h]
  right_eq := by
    rw [grid_terminal]
    exact max_eq_right ((finiteBandCut_le_mesh l).trans (by norm_num [freq]))
  ordered := fun j _ => max_le_max le_rfl (gridEdge_mono k (Nat.le_succ j))

def cellUpper (k j : ℕ) : ℚ :=
  (↑(25 * (stride k * entropyBudget k j)) : ℚ) / normalDen

private theorem cellUpper_nonneg (k j : ℕ) : 0 ≤ cellUpper k j := by unfold cellUpper; positivity

private theorem cellUpper_cast (k j : ℕ) :
    (cellUpper k j : ℝ) = fraction (25 * (stride k * entropyBudget k j)) normalDen := by
  simp only [cellUpper, fraction, Rat.cast_div, Rat.cast_natCast]

private theorem grid_cell_integral_le (F : Barrier) (s : Species) {k l j : ℕ}
    (hkl : k ≤ l) (hk : s ≠ .scalar → 2 ≤ k) (hk₄ : k ≤ 4) :
    thermalCellIntegral (gridEdge k j) (gridEdge k (j+1))
      (fun z => boson (Γ F s l z*thermal z)) ≤ ENNReal.ofReal (cellUpper k j : ℝ) := by
  let a := gridEdge k j
  let b := gridEdge k (j+1)
  let C := fraction (entropyBudget k j) budgetScale/(157/25)
  have ha : 0 ≤ a := by unfold a gridEdge freq; positivity
  have hC : 0 ≤ C := div_nonneg (fraction_nonneg _ _) (by norm_num)
  have hnorm : (157/25 : ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_d2]
  calc
    _ ≤ ∫⁻ _ in Ioc a b, ENNReal.ofReal C := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume)
        (measurableSet_Ioc (a := a) (b := b))] with z hz
      have h := entropy_cap F s hkl hk hk₄ (ha.trans_lt hz.1) hz.1.le hz.2
      apply ENNReal.ofReal_le_ofReal
      exact (div_le_div_of_nonneg_right h (by positivity)).trans
        (div_le_div_of_nonneg_left (fraction_nonneg _ _) (by norm_num) hnorm)
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul hC, cellUpper_cast]
      congr 1
      unfold C a b gridEdge freq fraction normalDen
      push_cast
      generalize entropyBudget k j = n
      generalize stride k = m
      norm_num only [budgetScale, Nat.cast_ofNat]
      ring

private def entropyRow (F : Barrier) (s : Species) (l : ℕ) (hl : start s ≤ l) :
    ThermalCellBrackets (finiteBandCut l) (3/2) (fun z => boson (Γ F s l z*thermal z)) where
  partition := rowPartition (group l) l
  lower := fun _ => 0
  upper := cellUpper (group l)
  lower_nonneg := fun _ _ => le_rfl
  upper_nonneg := fun j _ => cellUpper_nonneg _ j
  enclosed := by
    intro j _
    have hlo : ENNReal.ofReal ((0 : ℚ) : ℝ) = 0 := by norm_num
    refine ⟨hlo.le.trans zero_le, ?_⟩
    have hk (hs : s ≠ .scalar) : 2 ≤ group l := by
      have h : 2 ≤ l := by simpa [start, hs] using hl
      exact le_min h (by decide)
    have hsub : Ioc ((rowPartition (group l) l).edge j) ((rowPartition (group l) l).edge (j+1)) ⊆
        Ioc (gridEdge (group l) j) (gridEdge (group l) (j+1)) := by
      change Ioc (max (finiteBandCut l) (gridEdge (group l) j))
        (max (finiteBandCut l) (gridEdge (group l) (j+1))) ⊆ _
      rw [max_eq_right (cut_le_gridEdge_succ _ _ _)]
      exact Ioc_subset_Ioc_left (le_max_right _ _)
    exact (lintegral_mono_set hsub).trans
      (grid_cell_integral_le F s (min_le_left _ _) hk (min_le_right _ _))

private def entropyBrackets (F : Barrier) : RetainedBrackets F (fun _ r => boson r) where
  rows s l hl := entropyRow F s l (Finset.mem_Icc.mp hl).1

/-- Rational upper budget of a degree, in one species and one magnetic sublevel. -/
def rowUpper (l : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (384 / stride (group l)), cellUpper (group l) j

def totalUpper : ℚ := retainedTotal (fun _ l => rowUpper l)

private theorem upperTotal_eq (F : Barrier) : (entropyBrackets F).upperTotal = totalUpper := by
  have hs (s : Species) : retainedSectorSum (entropyBrackets F).rowUpper s =
      retainedSectorSum (fun _ l => rowUpper l) s := by
    unfold retainedSectorSum
    apply Finset.sum_congr rfl
    intro l hl
    simp only [RetainedBrackets.rowUpper, dite_eq_left hl, entropyBrackets, ThermalCellBrackets.upperSum,
      entropyRow, rowPartition, rowUpper]
  unfold RetainedBrackets.upperTotal totalUpper retainedTotal
  rw [hs, hs]

theorem retainedSigma_le (F : Barrier) : retainedSigma F ≤ (totalUpper : ℝ) := by
  have h := (entropyBrackets F).real_rate_bounds.2
  rw [upperTotal_eq] at h
  exact h

end QG.Scalar.Barriers.MeshEntropy
