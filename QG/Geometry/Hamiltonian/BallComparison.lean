import QG.Geometry.Constraints.FieldSpaces
import QG.Geometry.Constraints.NormComparison

/-! Comparison of the data and potential balls with the maximum norms on the weighted
completions. -/

noncomputable section
open scoped ENNReal
namespace QG.Geometry
open ScalarModel

private theorem sliceNorm_finite (n : ℕ) (r : ℝ) (z : Slice) : sliceNorm n r z < ∞ :=
  ENNReal.add_lt_top.mpr ⟨weighted_finite _ _ _,
    ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun j _ => weighted_finite n r (z.1.val i j)⟩

private theorem sliceNorm_field_le (n : ℕ) (r : ℝ) (z : Slice) :
    weightedNorm n r z.2 ≤ sliceNorm n r z :=
  le_self_add

private theorem sliceNorm_tensor_le (n : ℕ) (r : ℝ) (z : Slice) (i j : Axis) :
    weightedNorm n r (z.1.val i j) ≤ sliceNorm n r z := by
  calc
    _ ≤ ∑ k : Axis, weightedNorm n r (z.1.val i k) :=
      Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ _)
    _ ≤ ∑ a : Axis, ∑ k : Axis, weightedNorm n r (z.1.val a k) :=
      Finset.single_le_sum (f := fun a => ∑ k : Axis, weightedNorm n r (z.1.val a k))
        (fun _ _ => bot_le) (Finset.mem_univ _)
    _ ≤ _ := le_add_self

private theorem includeSlice_norm_le (n d : ℕ) (z : Slice) :
    ‖includeSlice n d z‖ ≤ (sliceNorm n (-3 / 4 - (d : ℝ)) z).toReal := by
  let r : ℝ := -3 / 4 - (d : ℝ)
  change ‖((fun i j => includeTest n d (z.1.val i j)), includeTest n d z.2)‖ ≤
    (sliceNorm n r z).toReal
  have hn : sliceNorm n r z ≠ ∞ := (sliceNorm_finite n r z).ne
  rw [Prod.norm_def, max_le_iff]
  refine ⟨?_, (norm_includeTest_le n d z.2).trans
    (ENNReal.toReal_mono hn (sliceNorm_field_le n r z))⟩
  rw [pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg]
  intro i
  rw [pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg]
  intro j
  exact (norm_includeTest_le n d (z.1.val i j)).trans
    (ENNReal.toReal_mono hn (sliceNorm_tensor_le n r z i j))

private theorem toReal_lt_of_lt_ofReal {a : ℝ≥0∞} {b : ℝ}
    (h : a < ENNReal.ofReal b) : a.toReal < b := by
  have hb : 0 < b := ENNReal.ofReal_pos.mp ((bot_le : 0 ≤ a).trans_lt h)
  simpa only [ENNReal.toReal_ofReal hb.le] using
    ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top h

theorem smallData_include {ε : ℝ} {z : Label} (h : smallData ε z) :
    ‖includeLabel 5 z‖ < ε := by
  let A := sliceNorm 8 (-3 / 4) z.1
  let B := sliceNorm 7 (-7 / 4) z.2
  have hAB : A + B < ENNReal.ofReal ε := h
  have hABfin := (hAB.trans ENNReal.ofReal_lt_top).ne
  have hnorm₁ : ‖includeSlice 8 0 z.1‖ ≤ A.toReal := by
    simpa only [Nat.cast_zero, sub_zero, A] using includeSlice_norm_le 8 0 z.1
  have hnorm₂ : ‖includeSlice 7 1 z.2‖ ≤ B.toReal := by
    simpa only [Nat.cast_one, show (-3 / 4 - 1 : ℝ) = -7 / 4 by norm_num, B] using
      includeSlice_norm_le 7 1 z.2
  change ‖(includeSlice 8 0 z.1, includeSlice 7 1 z.2)‖ < ε
  refine lt_of_le_of_lt ?_ (toReal_lt_of_lt_ofReal hAB)
  rw [Prod.norm_def, max_le_iff]
  exact ⟨hnorm₁.trans (ENNReal.toReal_mono hABfin le_self_add),
    hnorm₂.trans (ENNReal.toReal_mono hABfin le_add_self)⟩

private theorem potential_scalar_le (p : Potentials) :
    weightedNorm 8 (-3 / 4) p.u ≤ potentialNorm p :=
  le_self_add

private theorem potential_vector_le (p : Potentials) (i : Axis) :
    weightedNorm 8 (-3 / 4) (p.Y i) ≤ potentialNorm p := by
  calc
    _ ≤ ∑ k : Axis, weightedNorm 8 (-3 / 4) (p.Y k) :=
      Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ _)
    _ ≤ _ := le_add_self

theorem potential_lift {ρ : ℝ} {p : Potentials} (hp : RegularPotential p)
    (h : potentialNorm p < ENNReal.ofReal ρ) :
    ∃ u : Unknown 5, readPotential u = p ∧ ‖u‖ < ρ := by
  have hpfin : potentialNorm p < ∞ := h.trans ENNReal.ofReal_lt_top
  have hu0 := lt_of_le_of_lt (potential_scalar_le p) hpfin
  have hY0 (i : Axis) := lt_of_le_of_lt (potential_vector_le p i) hpfin
  obtain ⟨v, hv, hvnorm⟩ := exists_sobValue 7 0 p.u hp.1 (by simpa using hu0)
  have hY (i : Axis) : ∃ w : Sob 8 0, ⇑(sobValue 7 0 w) = p.Y i ∧
      ‖w‖ ≤ (weightedNorm 8 (-3 / 4) (p.Y i)).toReal := by
    simpa only [Nat.cast_zero, sub_zero] using
      exists_sobValue 7 0 (p.Y i) (hp.2.1 i) (by simpa using hY0 i)
  choose w hw hwnorm using hY
  refine ⟨(v, w), ?_, ?_⟩
  · cases p
    simp only [readPotential, hv, funext hw]
  · refine lt_of_le_of_lt ?_ (toReal_lt_of_lt_ofReal h)
    change ‖(v, w)‖ ≤ (potentialNorm p).toReal
    rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg]
    have hvnorm' : ‖v‖ ≤ (weightedNorm 8 (-3 / 4) p.u).toReal := by
      simpa only [Nat.cast_zero, sub_zero] using hvnorm
    exact ⟨hvnorm'.trans (ENNReal.toReal_mono hpfin.ne (potential_scalar_le p)),
      fun i => (hwnorm i).trans (ENNReal.toReal_mono hpfin.ne (potential_vector_le p i))⟩

theorem potential_le (u : Unknown 5)
    (hu : ∀ m : ℕ, ContDiff ℝ m (readPotential u).u)
    (hY : ∀ i (m : ℕ), ContDiff ℝ m ((readPotential u).Y i)) :
    potentialNorm (readPotential u) ≤ ENNReal.ofReal (4 * orderCount 8 * ‖u‖) := by
  let C := orderCount 8 * ‖u‖
  have hC : 0 ≤ C := mul_nonneg (orderCount_nonneg _) (norm_nonneg _)
  have hs : weightedNorm 8 (-3 / 4) (readPotential u).u ≤ ENNReal.ofReal C := by
    have hbound : weightedNorm 8 (-3 / 4) (readPotential u).u ≤
        ENNReal.ofReal (orderCount 8 * ‖u.1‖) := by
      simpa only [Nat.cast_zero, sub_zero, readPotential, show (7 + 1 : ℕ) = 8 by decide] using
        sobValue_weightedNorm_le (s := 7) (d := 0) u.1 hu
    refine hbound.trans ?_
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (by rw [Prod.norm_def]; exact le_max_left _ _)
      (orderCount_nonneg _)
  have hv (i : Axis) : weightedNorm 8 (-3 / 4) ((readPotential u).Y i) ≤ ENNReal.ofReal C := by
    have hbound : weightedNorm 8 (-3 / 4) ((readPotential u).Y i) ≤
        ENNReal.ofReal (orderCount 8 * ‖u.2 i‖) := by
      simpa only [Nat.cast_zero, sub_zero, readPotential, show (7 + 1 : ℕ) = 8 by decide] using
        sobValue_weightedNorm_le (s := 7) (d := 0) (u.2 i) (hY i)
    refine hbound.trans ?_
    apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul_of_nonneg_left ((norm_le_pi_norm u.2 i).trans ?_) (orderCount_nonneg _)
    rw [Prod.norm_def]
    exact le_max_right _ _
  calc
    potentialNorm (readPotential u) ≤ ENNReal.ofReal C + ∑ _ : Axis, ENNReal.ofReal C :=
      add_le_add hs (Finset.sum_le_sum fun i _ => hv i)
    _ = ENNReal.ofReal (C + ∑ _ : Axis, C) := by
      rw [ENNReal.ofReal_add hC (Finset.sum_nonneg fun _ _ => hC),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => hC)]
    _ = _ := by
      congr 1
      simp only [Axis, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C]
      push_cast
      ring

end QG.Geometry
