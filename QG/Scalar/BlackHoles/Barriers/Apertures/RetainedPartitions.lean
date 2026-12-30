import QG.Scalar.BlackHoles.Barriers.Apertures.Retained
import QG.Scalar.BlackHoles.Barriers.Apertures.CertifiedIntegral

/-! Exact aggregation of rational cell brackets on adjacent finite frequency partitions. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped ENNReal

namespace QG.Scalar.Barriers

/-- A finite partition by adjacent half-open intervals `(edge j, edge (j+1)]`. -/
structure ThermalPartition (a b : ℝ) where
  cells : ℕ
  edge : ℕ → ℝ
  left_eq : edge 0 = a
  right_eq : edge cells = b
  ordered : ∀ j < cells, edge j ≤ edge (j+1)

private theorem thermal_cells_sum (edge : ℕ → ℝ) (g : ℝ → ℝ) (n : ℕ)
    (ho : ∀ j < n, edge j ≤ edge (j+1)) :
    (∑ j ∈ Finset.range n, thermalCellIntegral (edge j) (edge (j+1)) g) =
      thermalCellIntegral (edge 0) (edge n) g := by
  induction n with
  | zero => simp [thermalCellIntegral]
  | succ n ih =>
    have hprev (j : ℕ) (hj : j < n) : edge j ≤ edge (j+1) := ho j (by omega)
    have hleft : edge 0 ≤ edge n := by
      have chain (k : ℕ) (hk : k ≤ n) : edge 0 ≤ edge k := by
        induction k with
        | zero => rfl
        | succ k ik => exact (ik (by omega)).trans (hprev k (by omega))
      exact chain n le_rfl
    have hright : edge n ≤ edge (n+1) := ho n (by omega)
    rw [Finset.sum_range_succ, ih hprev]
    unfold thermalCellIntegral
    rw [← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc hleft hright]

/-- A cell partition recovers the whole thermal integral exactly. -/
theorem ThermalPartition.sum_integrals {a b : ℝ} (P : ThermalPartition a b) (g : ℝ → ℝ) :
    (∑ j ∈ Finset.range P.cells, thermalCellIntegral (P.edge j) (P.edge (j+1)) g) =
      thermalCellIntegral a b g := by
  simpa only [P.left_eq, P.right_eq] using thermal_cells_sum P.edge g P.cells P.ordered

private theorem ofReal_sum_rat {ι : Type*} (I : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ I, 0 ≤ f i) :
    (∑ i ∈ I, ENNReal.ofReal (f i : ℝ)) = ENNReal.ofReal ((∑ i ∈ I, f i : ℚ) : ℝ) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi => show (0 : ℝ) ≤ f i by exact_mod_cast hf i hi)]
  simp

/-- Rational endpoints and comparisons for the normalized integral of each cell. -/
structure ThermalCellBrackets (a b : ℝ) (g : ℝ → ℝ) where
  partition : ThermalPartition a b
  lower : ℕ → ℚ
  upper : ℕ → ℚ
  lower_nonneg : ∀ j < partition.cells, 0 ≤ lower j
  upper_nonneg : ∀ j < partition.cells, 0 ≤ upper j
  enclosed : ∀ j < partition.cells,
    ENNReal.ofReal (lower j : ℝ) ≤
      thermalCellIntegral (partition.edge j) (partition.edge (j+1)) g ∧
    thermalCellIntegral (partition.edge j) (partition.edge (j+1)) g ≤
      ENNReal.ofReal (upper j : ℝ)

/-- Sum of the lower endpoints of the cell brackets. -/
def ThermalCellBrackets.lowerSum {a b : ℝ} {g : ℝ → ℝ}
    (C : ThermalCellBrackets a b g) : ℚ :=
  ∑ j ∈ Finset.range C.partition.cells, C.lower j

/-- Sum of the upper endpoints of the cell brackets. -/
def ThermalCellBrackets.upperSum {a b : ℝ} {g : ℝ → ℝ}
    (C : ThermalCellBrackets a b g) : ℚ :=
  ∑ j ∈ Finset.range C.partition.cells, C.upper j

theorem ThermalCellBrackets.lowerSum_nonneg {a b : ℝ} {g : ℝ → ℝ}
    (C : ThermalCellBrackets a b g) : 0 ≤ C.lowerSum :=
  Finset.sum_nonneg fun j hj => C.lower_nonneg j (Finset.mem_range.mp hj)

theorem ThermalCellBrackets.upperSum_nonneg {a b : ℝ} {g : ℝ → ℝ}
    (C : ThermalCellBrackets a b g) : 0 ≤ C.upperSum :=
  Finset.sum_nonneg fun j hj => C.upper_nonneg j (Finset.mem_range.mp hj)

/-- Sum the rational endpoints to bracket the whole normalized integral. -/
theorem ThermalCellBrackets.sum_bounds {a b : ℝ} {g : ℝ → ℝ}
    (C : ThermalCellBrackets a b g) :
    ENNReal.ofReal (C.lowerSum : ℝ) ≤ thermalCellIntegral a b g ∧
    thermalCellIntegral a b g ≤ ENNReal.ofReal (C.upperSum : ℝ) := by
  have hlo := ofReal_sum_rat (Finset.range C.partition.cells) C.lower
    (fun j hj => C.lower_nonneg j (Finset.mem_range.mp hj))
  have hhi := ofReal_sum_rat (Finset.range C.partition.cells) C.upper
    (fun j hj => C.upper_nonneg j (Finset.mem_range.mp hj))
  unfold lowerSum upperSum
  rw [← hlo, ← hhi, ← C.partition.sum_integrals g]
  exact ⟨Finset.sum_le_sum fun j hj => (C.enclosed j (Finset.mem_range.mp hj)).1,
    Finset.sum_le_sum fun j hj => (C.enclosed j (Finset.mem_range.mp hj)).2⟩

/-- The scalar and odd rows that enter the mode sum, with the cells of each row independent. -/
structure RetainedBrackets (F : Barrier) (φ : ℝ → ℝ → ℝ) where
  rows : ∀ s l, l ∈ Finset.Icc (start s) 6 →
    ThermalCellBrackets (finiteBandCut l) (3/2) (fun z => φ z (Γ F s l z * thermal z))

def RetainedBrackets.rowLower {F : Barrier} {φ : ℝ → ℝ → ℝ}
    (C : RetainedBrackets F φ) (s : Species) (l : ℕ) : ℚ :=
  if h : l ∈ Finset.Icc (start s) 6 then (C.rows s l h).lowerSum else 0

def RetainedBrackets.rowUpper {F : Barrier} {φ : ℝ → ℝ → ℝ}
    (C : RetainedBrackets F φ) (s : Species) (l : ℕ) : ℚ :=
  if h : l ∈ Finset.Icc (start s) 6 then (C.rows s l h).upperSum else 0

/-- Rational mode sum with all magnetic multiplicities. -/
def retainedSectorSum (q : Species → ℕ → ℚ) (s : Species) : ℚ :=
  ∑ l ∈ Finset.Icc (start s) 6, ((2 * l + 1 : ℕ) : ℚ) * q s l

/-- Rational sum of scalar and both spin-two contributions. -/
def retainedTotal (q : Species → ℕ → ℚ) : ℚ :=
  retainedSectorSum q .scalar + 2 * retainedSectorSum q .odd

def RetainedBrackets.lowerTotal {F : Barrier} {φ : ℝ → ℝ → ℝ}
    (C : RetainedBrackets F φ) : ℚ := retainedTotal C.rowLower

def RetainedBrackets.upperTotal {F : Barrier} {φ : ℝ → ℝ → ℝ}
    (C : RetainedBrackets F φ) : ℚ := retainedTotal C.rowUpper

private theorem retainedSectorSum_nonneg {q : Species → ℕ → ℚ} (s : Species)
    (hq : ∀ l ∈ Finset.Icc (start s) 6, 0 ≤ q s l) :
    0 ≤ retainedSectorSum q s := by
  exact Finset.sum_nonneg fun l hl => mul_nonneg (Nat.cast_nonneg _) (hq l hl)

private theorem retainedTotal_nonneg {q : Species → ℕ → ℚ}
    (hq : ∀ s l, l ∈ Finset.Icc (start s) 6 → 0 ≤ q s l) :
    0 ≤ retainedTotal q :=
  add_nonneg (retainedSectorSum_nonneg .scalar (hq .scalar))
    (mul_nonneg (by norm_num) (retainedSectorSum_nonneg .odd (hq .odd)))

private theorem rowLower_nonneg {F : Barrier} {φ : ℝ → ℝ → ℝ}
    (C : RetainedBrackets F φ) {s : Species} {l : ℕ} (h : l ∈ Finset.Icc (start s) 6) :
    0 ≤ C.rowLower s l := by
  simpa only [RetainedBrackets.rowLower, dite_eq_left h] using (C.rows s l h).lowerSum_nonneg

private theorem rowUpper_nonneg {F : Barrier} {φ : ℝ → ℝ → ℝ}
    (C : RetainedBrackets F φ) {s : Species} {l : ℕ} (h : l ∈ Finset.Icc (start s) 6) :
    0 ≤ C.rowUpper s l := by
  simpa only [RetainedBrackets.rowUpper, dite_eq_left h] using (C.rows s l h).upperSum_nonneg

theorem RetainedBrackets.lowerTotal_nonneg {F : Barrier} {φ : ℝ → ℝ → ℝ}
    (C : RetainedBrackets F φ) : 0 ≤ C.lowerTotal :=
  retainedTotal_nonneg fun _ _ h => rowLower_nonneg C h

theorem RetainedBrackets.upperTotal_nonneg {F : Barrier} {φ : ℝ → ℝ → ℝ}
    (C : RetainedBrackets F φ) : 0 ≤ C.upperTotal :=
  retainedTotal_nonneg fun _ _ h => rowUpper_nonneg C h

private theorem ofReal_retainedSectorSum {q : Species → ℕ → ℚ} (s : Species)
    (hq : ∀ l ∈ Finset.Icc (start s) 6, 0 ≤ q s l) :
    ENNReal.ofReal (retainedSectorSum q s : ℝ) =
      ∑ l ∈ Finset.Icc (start s) 6, ((2 * l + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (q s l : ℝ) := by
  unfold retainedSectorSum
  rw [← ofReal_sum_rat _ _ (fun l hl => mul_nonneg (Nat.cast_nonneg _) (hq l hl))]
  apply Finset.sum_congr rfl
  intro l _
  rw [Rat.cast_mul, Rat.cast_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

private theorem ofReal_retainedTotal {q : Species → ℕ → ℚ}
    (hq : ∀ s l, l ∈ Finset.Icc (start s) 6 → 0 ≤ q s l) :
    ENNReal.ofReal (retainedTotal q : ℝ) =
      ENNReal.ofReal (retainedSectorSum q .scalar : ℝ) +
        2 * ENNReal.ofReal (retainedSectorSum q .odd : ℝ) := by
  unfold retainedTotal
  have hs : 0 ≤ (retainedSectorSum q .scalar : ℝ) := by
    exact_mod_cast retainedSectorSum_nonneg .scalar (hq .scalar)
  have ho : 0 ≤ (retainedSectorSum q .odd : ℝ) := by
    exact_mod_cast retainedSectorSum_nonneg .odd (hq .odd)
  push_cast
  rw [ENNReal.ofReal_add hs (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ho),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem RetainedBrackets.sector_bounds {F : Barrier} {φ : ℝ → ℝ → ℝ}
    (C : RetainedBrackets F φ) (s : Species) :
    ENNReal.ofReal (retainedSectorSum C.rowLower s : ℝ) ≤ retainedSector F φ s ∧
    retainedSector F φ s ≤ ENNReal.ofReal (retainedSectorSum C.rowUpper s : ℝ) := by
  rw [ofReal_retainedSectorSum s (fun _ h => rowLower_nonneg C h),
    ofReal_retainedSectorSum s (fun _ h => rowUpper_nonneg C h)]
  unfold retainedSector
  constructor <;> apply Finset.sum_le_sum <;> intro l hl
  · exact mul_le_mul' le_rfl (by
      simpa only [RetainedBrackets.rowLower, dite_eq_left hl, retainedRow, thermalCellIntegral]
        using (C.rows s l hl).sum_bounds.1)
  · exact mul_le_mul' le_rfl (by
      simpa only [RetainedBrackets.rowUpper, dite_eq_left hl, retainedRow, thermalCellIntegral]
        using (C.rows s l hl).sum_bounds.2)

/-- Brackets for the retained mode sum in extended nonnegative reals. -/
theorem RetainedBrackets.rate_bounds {F : Barrier} {φ : ℝ → ℝ → ℝ}
    (C : RetainedBrackets F φ) :
    ENNReal.ofReal (C.lowerTotal : ℝ) ≤ retainedRate F φ ∧
    retainedRate F φ ≤ ENNReal.ofReal (C.upperTotal : ℝ) := by
  unfold lowerTotal upperTotal retainedRate
  rw [ofReal_retainedTotal (fun _ _ h => rowLower_nonneg C h),
    ofReal_retainedTotal (fun _ _ h => rowUpper_nonneg C h)]
  exact ⟨add_le_add (C.sector_bounds .scalar).1 (mul_le_mul' le_rfl (C.sector_bounds .odd).1),
    add_le_add (C.sector_bounds .scalar).2 (mul_le_mul' le_rfl (C.sector_bounds .odd).2)⟩

/-- Exact rational bracket endpoints for the real retained mode sum. -/
theorem RetainedBrackets.real_rate_bounds {F : Barrier} {φ : ℝ → ℝ → ℝ}
    (C : RetainedBrackets F φ) :
    (C.lowerTotal : ℝ) ≤ (retainedRate F φ).toReal ∧
    (retainedRate F φ).toReal ≤ (C.upperTotal : ℝ) := by
  have hf : retainedRate F φ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top C.rate_bounds.2
  have hl : 0 ≤ (C.lowerTotal : ℝ) := by exact_mod_cast C.lowerTotal_nonneg
  have hu : 0 ≤ (C.upperTotal : ℝ) := by exact_mod_cast C.upperTotal_nonneg
  exact ⟨(ENNReal.toReal_ofReal hl).symm.trans_le (ENNReal.toReal_mono hf C.rate_bounds.1),
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top C.rate_bounds.2).trans_eq (ENNReal.toReal_ofReal hu)⟩

end QG.Scalar.Barriers
