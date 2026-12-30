import QG.Geometry.Hamiltonian.SortedNorm
import QG.Geometry.Hamiltonian.WeightedParity

/-! The norm uses a sum over all fields, and counts each derivative multi-index once. The
four-field norm applies also to gauge sources. -/

noncomputable section
open scoped ENNReal
namespace QG.Geometry
open ScalarModel

variable {s n d : ℕ}

def sliceSum (Z : SobSlice n d) : ℝ := sobSum Z.2 + ∑ i, ∑ j, sobSum (Z.1 i j)

def dataSum (Z : FreeData s) : ℝ := sliceSum Z.1 + sliceSum Z.2

def fourSum (u : Sob n d × SobVector n d) : ℝ := sobSum u.1 + ∑ i, sobSum (u.2 i)

theorem norm_le_sliceSum (Z : SobSlice n d) : ‖Z‖ ≤ sliceSum Z := by
  have hp (i : Axis) : 0 ≤ ∑ j, sobSum (Z.1 i j) :=
    Finset.sum_nonneg fun _ _ => sobSum_nonneg _
  have hz := Finset.sum_nonneg (s := Finset.univ) fun i _ => hp i
  rw [Prod.norm_def, sliceSum, max_le_iff]
  refine ⟨?_, (norm_le_sobSum Z.2).trans (le_add_of_nonneg_right hz)⟩
  have h := add_nonneg (sobSum_nonneg Z.2) hz
  rw [pi_norm_le_iff_of_nonneg h]
  intro i
  rw [pi_norm_le_iff_of_nonneg h]
  intro j
  calc
    _ ≤ sobSum (Z.1 i j) := norm_le_sobSum _
    _ ≤ ∑ k, sobSum (Z.1 i k) :=
      Finset.single_le_sum (fun _ _ => sobSum_nonneg _) (Finset.mem_univ _)
    _ ≤ ∑ k, ∑ l, sobSum (Z.1 k l) :=
      Finset.single_le_sum (fun k _ => hp k) (Finset.mem_univ _)
    _ ≤ _ := le_add_of_nonneg_left (sobSum_nonneg _)

theorem sliceSum_le (Z : SobSlice n d) : sliceSum Z ≤ 10 * orderCount n * ‖Z‖ := by
  have h (u : Sob n d) (hu : ‖u‖ ≤ ‖Z‖) : sobSum u ≤ orderCount n * ‖Z‖ :=
    (sobSum_le _).trans (mul_le_mul_of_nonneg_left hu (orderCount_nonneg n))
  calc
    _ ≤ orderCount n * ‖Z‖ + ∑ _ : Axis, ∑ _ : Axis, orderCount n * ‖Z‖ :=
      add_le_add (h _ (norm_snd_le _)) (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => h _ ((norm_le_pi_norm (Z.1 i) j).trans
          ((norm_le_pi_norm Z.1 i).trans (norm_fst_le _))))
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem norm_le_dataSum (Z : FreeData s) : ‖Z‖ ≤ dataSum Z := by
  have hq := norm_le_sliceSum Z.1
  have hp := norm_le_sliceSum Z.2
  rw [Prod.norm_def, dataSum]
  exact max_le (hq.trans (le_add_of_nonneg_right ((norm_nonneg _).trans hp)))
    (hp.trans (le_add_of_nonneg_left ((norm_nonneg _).trans hq)))

theorem dataSum_le (Z : FreeData s) :
    dataSum Z ≤ (10 * orderCount (s+3) + 10 * orderCount (s+2)) * ‖Z‖ := by
  rw [add_mul]
  have h (k : ℕ) : 0 ≤ 10 * orderCount k := mul_nonneg (by norm_num) (orderCount_nonneg _)
  exact add_le_add
    ((sliceSum_le _).trans (mul_le_mul_of_nonneg_left (norm_fst_le _) (h _)))
    ((sliceSum_le _).trans (mul_le_mul_of_nonneg_left (norm_snd_le _) (h _)))

theorem norm_le_fourSum (u : Sob n d × SobVector n d) : ‖u‖ ≤ fourSum u := by
  have hv : 0 ≤ ∑ i, sobSum (u.2 i) := Finset.sum_nonneg fun _ _ => sobSum_nonneg _
  rw [Prod.norm_def, fourSum, max_le_iff]
  refine ⟨(norm_le_sobSum u.1).trans (le_add_of_nonneg_right hv), ?_⟩
  rw [pi_norm_le_iff_of_nonneg (add_nonneg (sobSum_nonneg _) hv)]
  intro i
  calc
    _ ≤ sobSum (u.2 i) := norm_le_sobSum _
    _ ≤ ∑ k, sobSum (u.2 k) :=
      Finset.single_le_sum (fun _ _ => sobSum_nonneg _) (Finset.mem_univ _)
    _ ≤ _ := le_add_of_nonneg_left (sobSum_nonneg _)

theorem fourSum_le (u : Sob n d × SobVector n d) :
    fourSum u ≤ 4 * orderCount n * ‖u‖ := by
  have h (v : Sob n d) (hv : ‖v‖ ≤ ‖u‖) : sobSum v ≤ orderCount n * ‖u‖ :=
    (sobSum_le _).trans (mul_le_mul_of_nonneg_left hv (orderCount_nonneg n))
  calc
    _ ≤ orderCount n * ‖u‖ + ∑ _ : Axis, orderCount n * ‖u‖ :=
      add_le_add (h _ (norm_fst_le _)) (Finset.sum_le_sum fun i _ =>
        h _ ((norm_le_pi_norm u.2 i).trans (norm_snd_le _)))
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem sliceSum_test (n d : ℕ) (z : Slice) :
    ENNReal.ofReal (sliceSum (includeSlice n d z)) = sliceNorm n (-3/4 - (d : ℝ)) z := by
  change ENNReal.ofReal (sobSum (includeTest n d z.2) +
    ∑ i, ∑ j, sobSum (includeTest n d (z.1.val i j))) = _
  rw [ENNReal.ofReal_add (sobSum_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sobSum_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sobSum_nonneg _)]
  simp only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sobSum_nonneg _), sobSum_test, sliceNorm]

theorem smallData_iff {r : ℝ} (z : Label) :
    smallData r z ↔ dataSum (includeLabel 5 z) < r := by
  have h := (norm_nonneg _).trans (norm_le_dataSum (includeLabel 5 z))
  rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg h]
  change _ ↔ ENNReal.ofReal (sliceSum (includeSlice 8 0 z.1) +
    sliceSum (includeSlice 7 1 z.2)) < _
  rw [ENNReal.ofReal_add ((norm_nonneg _).trans (norm_le_sliceSum _))
    ((norm_nonneg _).trans (norm_le_sliceSum _)), sliceSum_test, sliceSum_test]
  norm_num [smallData]

theorem fourSum_smooth (u : Unknown 5) (hu : ∀ m : ℕ, ContDiff ℝ m (readPotential u).u)
    (hY : ∀ i (m : ℕ), ContDiff ℝ m ((readPotential u).Y i)) :
    ENNReal.ofReal (fourSum u) = potentialNorm (readPotential u) := by
  rw [fourSum, ENNReal.ofReal_add (sobSum_nonneg _) (Finset.sum_nonneg fun _ _ => sobSum_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sobSum_nonneg _)]
  unfold potentialNorm
  apply congrArg₂ (· + ·)
  · simpa only [Nat.cast_zero, sub_zero, readPotential] using sobSum_smooth u.1 hu
  · exact Finset.sum_congr rfl fun i _ => by
      simpa only [Nat.cast_zero, sub_zero, readPotential] using sobSum_smooth (u.2 i) (hY i)

theorem Parity.data_sum (e : Parity) (Z : FreeData s) : dataSum (e.dataMap s Z) = dataSum Z := by
  cases e with
  | reversal =>
    change sliceSum Z.1 + sliceSum (-Z.2) = _
    simp only [dataSum, sliceSum, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, sobSum_neg]
  | scalar =>
    change sliceSum (Z.1.1, -Z.1.2) + sliceSum (Z.2.1, -Z.2.2) = _
    simp only [dataSum, sliceSum, sobSum_neg]

end QG.Geometry
