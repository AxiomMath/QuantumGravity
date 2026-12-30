import QG.Scalar.BlackHoles.Binding.Occupation.RadialTiles

/-! The even and odd radial dyadic tiles of the ordinary momentum space. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel Function

namespace QG.Scalar.Binding.OccupiedDyadicTiles

/-- Consecutive powers of two partition the positive momentum radii. -/
def annulus (i : ℤ) : Set Space3 :=
  {k | ‖k‖ ∈ Ico ((2 : ℝ) ^ i) ((2 : ℝ) ^ (i + 1))}

theorem annulus_measurable (i : ℤ) : MeasurableSet (annulus i) :=
  measurable_norm measurableSet_Ico

theorem annulus_radial (i : ℤ) (k l : Space3) (h : ‖k‖ = ‖l‖) :
    k ∈ annulus i ↔ l ∈ annulus i := by
  simp only [annulus, mem_ofPred_eq, h]

private theorem annulus_index {i j : ℤ} {k : Space3}
    (hi : k ∈ annulus i) (hj : k ∈ annulus j) : i = j := by
  obtain ⟨hil, hiu⟩ := hi
  obtain ⟨hjl, hju⟩ := hj
  by_contra! h
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact (not_lt_of_ge ((zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show i + 1 ≤ j by omega)).trans hjl)) hiu
  · exact (not_lt_of_ge ((zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show j + 1 ≤ i by omega)).trans hil)) hju

private theorem annuli_cover {k : Space3} (hk : k ≠ 0) : ∃ i, k ∈ annulus i :=
  exists_mem_Ico_zpow (norm_pos_iff.mpr hk) (by norm_num : (1 : ℝ) < 2)

private theorem ae_momentum_ne_zero : ∀ᵐ k : Space3 ∂volume, k ≠ 0 :=
  compl_mem_ae_iff.2 (measure_singleton 0)

private theorem annulus_smul (i j : ℤ) (k : Space3) :
    k ∈ annulus j ↔ ((2 : ℝ) ^ (i - j)) • k ∈ annulus i := by
  let s : ℝ := (2 : ℝ) ^ (i - j)
  have hs : 0 < s := zpow_pos (by norm_num) _
  have hlo : s * (2 : ℝ) ^ j = (2 : ℝ) ^ i := by
    dsimp only [s]
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
  have hhi : s * (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ (i + 1) := by
    dsimp only [s]
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← add_assoc, sub_add_cancel]
  change ((2 : ℝ) ^ j ≤ ‖k‖ ∧ ‖k‖ < (2 : ℝ) ^ (j + 1)) ↔
    ((2 : ℝ) ^ i ≤ ‖s • k‖ ∧ ‖s • k‖ < (2 : ℝ) ^ (i + 1))
  rw [norm_smul, Real.norm_of_nonneg hs.le, ← hlo, ← hhi, mul_le_mul_iff_of_pos_left hs,
    mul_lt_mul_iff_of_pos_left hs]

/-- The union of the even dyadic annuli. -/
def band : Set Space3 := ⋃ i : ℤ, annulus (2 * i)

theorem measurable : MeasurableSet band :=
  MeasurableSet.iUnion fun i => annulus_measurable (2 * i)

theorem radial (k l : Space3) (h : ‖k‖ = ‖l‖) : k ∈ band ↔ l ∈ band := by
  simp only [band, mem_iUnion, annulus_radial _ k l h]

private theorem complement_odd {k : Space3} (hk : k ≠ 0) :
    k ∈ bandᶜ ↔ ∃ i : ℤ, k ∈ annulus (2 * i + 1) := by
  simp only [mem_compl_iff, band, mem_iUnion]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := annuli_cover hk
    by_cases hjEven : j % 2 = 0
    · have he : j = 2 * (j / 2) := by omega
      exact (h ⟨j / 2, he ▸ hj⟩).elim
    · have ho : j = 2 * (j / 2) + 1 := by omega
      exact ⟨j / 2, ho ▸ hj⟩
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    have h := annulus_index hi hj
    omega

private def tiles (offset : ℤ) {V : Set Space3}
    (hV : ∀ᵐ k ∂volume, k ∈ V ↔ ∃ i : ℤ, k ∈ annulus (2 * i + offset)) :
    RadialTiles ℤ V where
  source := annulus
  target i := annulus (2 * i + offset)
  scale i := (2 : ℝ) ^ (i - (2 * i + offset))
  positive _ := zpow_pos (by norm_num) _
  measurable_source := annulus_measurable
  measurable_target i := annulus_measurable (2 * i + offset)
  radial i := annulus_radial (2 * i + offset)
  pullback i := annulus_smul i (2 * i + offset)
  disjoint_source := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj => hij (annulus_index hi hj)
  disjoint_target := by
    intro i j hij
    apply disjoint_left.mpr
    intro k hi hj
    have h := annulus_index hi hj
    exact hij (by omega)
  covers := ae_momentum_ne_zero.mono fun _ hk => annuli_cover hk
  image := hV

/-- The full momentum space dilated piecewise onto the even annuli. -/
def even : RadialTiles ℤ band :=
  tiles 0 (Eventually.of_forall fun k => by simp only [band, mem_iUnion, add_zero])

/-- The full momentum space dilated piecewise onto the odd annuli. -/
def odd : RadialTiles ℤ bandᶜ :=
  tiles 1 (ae_momentum_ne_zero.mono fun _ hk => complement_odd hk)

end QG.Scalar.Binding.OccupiedDyadicTiles
