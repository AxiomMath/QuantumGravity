import QG.Canonical.BlackHoles.MovingProduct

/-! The clipped moving-cell mesh on the released working frequencies.
The scale floor uses rounding in the fourth-root coordinate of the cell midpoint. -/

noncomputable section
open Filter
open QG.ScalarModel.BH
open QG.Canonical.MovingProduct

namespace QG.Scalar.Binding.MovingMesh

private theorem radius_pos (j : ℕ) : 0 < r j := by
  unfold r
  positivity

private theorem mesh_pos (j : ℕ) : 0 < (r j) ^ (-2 : ℝ) :=
  Real.rpow_pos_of_pos (radius_pos j) _

private theorem mesh_eq_inv (j : ℕ) : (r j) ^ (-2 : ℝ) = ((r j) ^ 2)⁻¹ := by
  rw [Real.rpow_neg (radius_pos j).le]
  exact congrArg Inv.inv (Real.rpow_natCast (r j) 2)

private theorem lower_le_edge (a : Cell) (i : ℕ) : r a.dyad / 5 ≤ edge a i := by
  apply le_min
  · linarith [radius_pos a.dyad]
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (mesh_pos a.dyad).le)

/-- The band is half-open even in the final clipped cell. -/
theorem mem_band_iff {a : Cell} {η : ℝ} :
    η ∈ a.band ↔ η ∈ Set.Ico (r a.dyad / 5) (21 * r a.dyad / 10) ∧
      indexAt a.dyad η = a.index := by
  have hsquare : 0 < (r a.dyad) ^ 2 := pow_pos (radius_pos a.dyad) _
  have hlower (i : ℕ) :
      (i : ℝ) ≤ (η - r a.dyad / 5) * (r a.dyad) ^ 2 ↔
        r a.dyad / 5 + i * (r a.dyad) ^ (-2 : ℝ) ≤ η := by
    rw [mesh_eq_inv, ← div_eq_mul_inv, ← div_le_iff₀ hsquare]
    constructor <;> intro h <;> linarith
  have hupper (i : ℕ) :
      (η - r a.dyad / 5) * (r a.dyad) ^ 2 < (i : ℝ) ↔
        η < r a.dyad / 5 + i * (r a.dyad) ^ (-2 : ℝ) := by
    rw [mesh_eq_inv, ← div_eq_mul_inv, ← lt_div_iff₀ hsquare]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    have hcap := h.2.trans_le (min_le_left _ _)
    have hstart := (lower_le_edge a a.index).trans h.1
    have hl := (min_le_iff.mp h.1).resolve_left (not_le_of_gt hcap)
    have hu := h.2.trans_le (min_le_right _ _)
    refine ⟨⟨hstart, hcap⟩, (Nat.floor_eq_iff (mul_nonneg (sub_nonneg.mpr hstart) hsquare.le)).mpr ?_⟩
    exact ⟨(hlower a.index).mpr hl, by
      simpa only [Nat.cast_add, Nat.cast_one] using (hupper (a.index + 1)).mpr hu⟩
  · rintro ⟨⟨hstart, hcap⟩, hi⟩
    have h := (Nat.floor_eq_iff (mul_nonneg (sub_nonneg.mpr hstart) hsquare.le)).mp hi
    exact ⟨(min_le_right _ _).trans ((hlower a.index).mp h.1), lt_min hcap
      ((hupper (a.index + 1)).mp (by simpa only [Nat.cast_add, Nat.cast_one] using h.2))⟩

/-- Every selected working read belongs to the band of its canonical cell. -/
theorem fromRead_good {q : Front.Fine} {d η : ℝ} (side parity : Bool)
    (h : QG.Canonical.ReleasedColumn.workingFrequencies q.1.1 d η) :
    (Cell.fromRead q η side parity).good d η := by
  refine ⟨mem_band_iff.mpr ⟨⟨h.2.1.1.le, h.2.1.2⟩, rfl⟩, h⟩

/-- On a fixed dyad, sign and parity, the working frequency belongs to
exactly one cell, namely the one constructed by `Cell.fromRead`. -/
theorem fromRead_unique {q : Front.Fine} {d η : ℝ} (side parity : Bool)
    (h : QG.Canonical.ReleasedColumn.workingFrequencies q.1.1 d η) :
    ∃! a : Cell, a.dyad = q.1.1 ∧ a.positive = side ∧ a.parity = parity ∧ η ∈ a.band := by
  refine ⟨Cell.fromRead q η side parity, ⟨rfl, rfl, rfl, (fromRead_good side parity h).1⟩, ?_⟩
  rintro ⟨j, s, p, i⟩ ⟨hj, hs, hp, hband⟩
  have hi := (mem_band_iff.mp hband).2
  simp_all only [Cell.fromRead]

/-- Clipping at the top of the radial window can only shrink the usual mesh width. -/
theorem band_width_le (a : Cell) :
    edge a (a.index + 1) - edge a a.index ≤ (r a.dyad) ^ (-2 : ℝ) := by
  unfold edge
  by_cases h : r a.dyad / 5 + a.index * (r a.dyad) ^ (-2 : ℝ) ≤ 21 * r a.dyad / 10
  · rw [min_eq_right h]
    apply sub_le_iff_le_add.mpr
    refine (min_le_right _ _).trans ?_
    push_cast
    ring_nf
    exact le_rfl
  · rw [min_eq_left (le_of_not_ge h)]
    linarith [min_le_left (21 * r a.dyad / 10)
      (r a.dyad / 5 + (↑(a.index + 1) : ℝ) * (r a.dyad) ^ (-2 : ℝ)), mesh_pos a.dyad]

theorem abs_sub_mid_le {a : Cell} {η : ℝ} (h : η ∈ a.band) :
    |η - a.mid| ≤ (r a.dyad) ^ (-2 : ℝ) / 2 := by
  have hlo := h.1
  have hhi := h.2
  rw [Cell.mid, abs_le]
  constructor <;> linarith [band_width_le a]

/-- The hard frequency meets the radial part of the enlarged cut in the selected cell. -/
theorem fromRead_enlarged_frequency {q : Front.Fine} {d η : ℝ} (side parity : Bool)
    (h : QG.Canonical.ReleasedColumn.workingFrequencies q.1.1 d η) :
    let a := Cell.fromRead q η side parity
    d ∈ Set.Ioo (r a.dyad / 4) (3 * r a.dyad) ∧
      |d - a.mid| ≤ (r a.dyad) ^ (-1 / 4 : ℝ) + (r a.dyad) ^ (-2 : ℝ) := by
  dsimp only
  let a := Cell.fromRead q η side parity
  change d ∈ Set.Ioo (r a.dyad / 4) (3 * r a.dyad) ∧
    |d - a.mid| ≤ (r a.dyad) ^ (-1 / 4 : ℝ) + (r a.dyad) ^ (-2 : ℝ)
  refine ⟨h.1, ?_⟩
  calc
    |d - a.mid| = |(d - η) + (η - a.mid)| := by rw [sub_add_sub_cancel]
    _ ≤ |d - η| + |η - a.mid| := abs_add_le _ _
    _ ≤ (r a.dyad) ^ (-1 / 4 : ℝ) + (r a.dyad) ^ (-2 : ℝ) := by
      have hmid := abs_sub_mid_le (fromRead_good side parity h).1
      exact add_le_add h.2.2 (hmid.trans (by linarith [mesh_pos a.dyad]))

/-- An explicit radius threshold for the rounded fourth-root index,
uniform over all cells of the dyad. -/
theorem scaleIndex_ge_of_radius (first : ℕ) (a : Cell)
    (h : 5 * ((first : ℝ) + 1 / 2) ^ 4 ≤ r a.dyad) : first ≤ a.scaleIndex := by
  have hlower : r a.dyad / 5 ≤ a.mid := by
    unfold Cell.mid
    linarith [lower_le_edge a a.index, lower_le_edge a (a.index + 1)]
  have hmid : ((first : ℝ) + 1 / 2) ^ 4 ≤ a.mid := by linarith only [h, hlower]
  have hroot := Real.rpow_le_rpow (by positivity) hmid (by norm_num : 0 ≤ (1 / 4 : ℝ))
  have hbase : 0 ≤ (first : ℝ) + 1 / 2 := by positivity
  rw [← Real.rpow_natCast ((first : ℝ) + 1 / 2) 4, ← Real.rpow_mul hbase] at hroot
  norm_num at hroot
  have hceil : (first : ℝ) ≤ (a.scaleIndex : ℝ) :=
    (by linarith : (first : ℝ) ≤ a.mid ^ (1 / 4 : ℝ) - 1 / 2).trans (Nat.le_ceil _)
  exact_mod_cast hceil

theorem eventually_scaleIndex_ge (first : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ a : Cell, a.dyad = j → first ≤ a.scaleIndex := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hr.eventually_ge_atTop (5 * ((first : ℝ) + 1 / 2) ^ 4)] with j hj a ha
  exact scaleIndex_ge_of_radius first a (ha.symm ▸ hj)

/-- The same floor holds uniformly on the active dyads as the outer scale grows. -/
theorem eventually_active_scaleIndex_ge (first : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ a : Cell, active R a.dyad → first ≤ a.scaleIndex := by
  filter_upwards [eventually_ge_atTop (20 * ((first : ℝ) + 1 / 2) ^ 4)] with R hR a ha
  apply scaleIndex_ge_of_radius
  linarith only [hR, ha.1]

end QG.Scalar.Binding.MovingMesh
