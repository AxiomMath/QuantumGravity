import QG.Scalar.Geometry.Radial.Evolution.RadialGrowingProjection

/-! The largest relative activation date of a fixed native dyad. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH QG.Canonical.BH

private theorem active_index_le_add_four {R : ℝ} {j k : ℕ} (hj : active R j)
    (hk : active R k) : k ≤ j + 4 := by
  apply (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
  change r k ≤ r (j + 4)
  simp only [r, pow_add]
  change r k ≤ r j * (2 : ℝ)^4
  have h₁ := hj.1
  have h₂ := hk.2
  linarith

private theorem schedule_h_monotone (s : Schedule) : Monotone s.h := by
  apply monotone_nat_of_le_succ
  intro j
  have hj := (s.slow s.h (by simp)).2.2 j
  simpa only [one_mul] using (le_div_iff₀ hj).mp (s.adjacent j).1

private theorem active_real_pos {R : ℝ} {j : ℕ} (hR : active R j) : 0 < R := by
  have hr : 0 < r j := by unfold r; positivity
  have h := hR.2
  linarith

private theorem activation_relative_eq (s : Schedule) {R : ℝ} {j : ℕ} (hR : active R j) :
    2 * activation s R / R = 200 * sSup (s.h '' {k | active R k}) := by
  unfold activation
  field_simp [(active_real_pos hR).ne']
  ring

/-- The end of every actual relative activation slab meeting a fixed dyad is
bounded by the clock at the fourth higher dyad of the original schedule. -/
theorem activation_relative_le_fourth (s : Schedule) {R : ℝ} {j : ℕ} (hR : active R j) :
    2 * activation s R / R ≤ 200 * s.h (j + 4) := by
  rw [activation_relative_eq s hR]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine csSup_le (s := s.h '' {k | active R k}) ⟨s.h j, ⟨j, hR, rfl⟩⟩ ?_
  rintro _ ⟨k, hk, rfl⟩
  exact schedule_h_monotone s (active_index_le_add_four hR hk)

private theorem active_at_four_mul (j : ℕ) : active (4 * r j) j := by
  have hr : 0 ≤ r j := by unfold r; positivity
  constructor <;> linarith

/-- The upper endpoint is attained at four times the native radius, with both
boundary dyads retained by the original closed active set. -/
theorem activation_relative_four_mul (s : Schedule) (j : ℕ) :
    2 * activation s (4 * r j) / (4 * r j) = 200 * s.h (j + 4) := by
  have hj := active_at_four_mul j
  apply le_antisymm (activation_relative_le_fourth s hj)
  rw [activation_relative_eq s hj]
  have hr : 0 ≤ r j := by unfold r; positivity
  have hR : active (4 * r j) (j + 4) := by
    have he : r (j + 4) = 16 * r j := by unfold r; rw [pow_add]; ring
    constructor <;> linarith
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact le_csSup ⟨s.h (j + 4), fun b hb => by
    obtain ⟨k, hk, rfl⟩ := hb
    exact schedule_h_monotone s (active_index_le_add_four hj hk)⟩ ⟨j + 4, hR, rfl⟩

/-- The union of the original relative activation slabs over all radii at
which a given dyad is active is exactly one closed interval. -/
theorem exists_active_activation_date_iff (s : Schedule) (j : ℕ) (t : ℝ) :
    (∃ R, active R j ∧ t ∈ Icc 0 (2 * activation s R / R)) ↔
      t ∈ Icc 0 (200 * s.h (j + 4)) := by
  constructor
  · rintro ⟨R, hR, ht⟩
    exact ⟨ht.1, ht.2.trans (activation_relative_le_fourth s hR)⟩
  · intro ht
    exact ⟨4 * r j, active_at_four_mul j, (activation_relative_four_mul s j).symm ▸ ht⟩

end QG.Scalar.Geometry
