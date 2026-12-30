import QG.Scalar.BlackHoles.Binding.Occupation.RadialTiles

/-! Shift the forward radial orbit of the closed travelling chart by one step. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.ReleasedColumn (travelChart)

namespace QG.Scalar.Binding.OccupiedChartTiles

private def height (j : ℕ) : ℝ := growth (r j) ^ 16

private theorem height_pos (j : ℕ) : 0 < height j :=
  pow_pos (Canonical.Aperture.growth_pos (by unfold r; positivity)) _

private def step (j : ℕ) : ℝ := height j ^ 2 + 1

private theorem step_one (j : ℕ) : 1 < step j := by
  exact lt_add_of_pos_left 1 (pow_pos (height_pos j) 2)

private theorem step_pos (j : ℕ) : 0 < step j := zero_lt_one.trans (step_one j)

private theorem chart_measurable (c : Constants) (j : ℕ) : MeasurableSet (travelChart c j) := by
  have h : Measurable (fun k : Space3 => r j * frequency c k) := by
    unfold frequency
    fun_prop
  exact h (show MeasurableSet (plateau (r j) 16) from measurableSet_Icc)

private theorem chart_bounds (c : Constants) (j : ℕ) (k : Space3) :
    k ∈ travelChart c j ↔ (height j)⁻¹ ≤ r j * frequency c k ∧ r j * frequency c k ≤ height j := by
  simp only [travelChart, mem_ofPred_eq, plateau, mem_Icc, zpow_neg, zpow_natCast, height]

private theorem scaledFrequency (c : Constants) (j : ℕ) {s : ℝ} (hs : 0 ≤ s) (k : Space3) :
    r j * frequency c (s • k) = s * (r j * frequency c k) := by
  simp only [frequency, norm_smul, Real.norm_of_nonneg hs]
  ring

/-- A positive step of the orbit is strictly above the original chart,
including its upper boundary. -/
private theorem chart_not_step {c : Constants} {j : ℕ} {k : Space3}
    (hk : k ∈ travelChart c j) (n : ℕ) : (step j)⁻¹ ^ (n + 1) • k ∉ travelChart c j := by
  intro hs
  have hlo := ((chart_bounds c j _).mp hs).1
  have hhi := ((chart_bounds c j k).mp hk).2
  have hpow := pow_pos (step_pos j) (n + 1)
  rw [scaledFrequency c j (pow_nonneg (inv_nonneg.mpr (step_pos j).le) _),
    inv_pow, inv_mul_eq_div, le_div_iff₀ hpow] at hlo
  have hstep : step j ≤ step j ^ (n + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_left (step_pos j).le (one_le_pow₀ (step_one j).le)
  apply (not_lt_of_ge hhi)
  calc
    height j < height j + (height j)⁻¹ := lt_add_of_pos_right _ (inv_pos.mpr (height_pos j))
    _ = (height j)⁻¹ * step j := by
      rw [step, mul_add, mul_one, pow_two, ← mul_assoc, inv_mul_cancel₀ (height_pos j).ne', one_mul]
    _ ≤ (height j)⁻¹ * step j ^ (n + 1) :=
      mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr (height_pos j).le)
    _ ≤ r j * frequency c k := hlo

private def orbit (c : Constants) (j : ℕ) : Set Space3 :=
  ⋃ n : ℕ, (fun k : Space3 => (step j)⁻¹ ^ n • k) ⁻¹' travelChart c j

private theorem mem_orbit {c : Constants} {j : ℕ} {k : Space3} :
    k ∈ orbit c j ↔ ∃ n : ℕ, (step j)⁻¹ ^ n • k ∈ travelChart c j := by
  simp only [orbit, mem_iUnion, mem_preimage]

private theorem chart_subset_orbit (c : Constants) (j : ℕ) : travelChart c j ⊆ orbit c j := by
  intro k hk
  exact mem_orbit.mpr ⟨0, by simpa only [pow_zero, one_smul] using hk⟩

private theorem orbit_measurable (c : Constants) (j : ℕ) : MeasurableSet (orbit c j) := by
  apply MeasurableSet.iUnion
  intro n
  exact (chart_measurable c j).preimage (by fun_prop)

private theorem orbit_radial (c : Constants) (j : ℕ) (k l : Space3) (h : ‖k‖ = ‖l‖) :
    k ∈ orbit c j ↔ l ∈ orbit c j := by
  simp only [mem_orbit, travelChart, mem_ofPred_eq, frequency, norm_smul, h]

private theorem chart_radial (c : Constants) (j : ℕ) (k l : Space3) (h : ‖k‖ = ‖l‖) :
    k ∈ travelChart c j ↔ l ∈ travelChart c j := by
  simp only [travelChart, mem_ofPred_eq, frequency, h]

private theorem shift_iff (c : Constants) (j : ℕ) (k : Space3) :
    k ∈ orbit c j \ travelChart c j ↔ (step j)⁻¹ • k ∈ orbit c j := by
  simp only [mem_sdiff, mem_orbit]
  constructor
  · rintro ⟨⟨_ | n, hn⟩, hk⟩
    · exact (hk (by simpa only [pow_zero, one_smul] using hn)).elim
    · exact ⟨n, by simpa only [pow_succ, smul_smul] using hn⟩
  · rintro ⟨n, hn⟩
    have hs : (step j)⁻¹ ^ (n + 1) • k ∈ travelChart c j := by
      simpa only [pow_succ, smul_smul] using hn
    exact ⟨⟨n + 1, hs⟩, fun hk => chart_not_step hk n hs⟩

/-- Keep the complement of the orbit fixed and push the orbit forward
by one dilation onto the orbit with the original chart removed. -/
def tiles (c : Constants) (j : ℕ) : RadialTiles Bool (travelChart c j)ᶜ := by
  let D := orbit c j
  refine
    { source := fun i => if i then D else Dᶜ
      target := fun i => if i then D \ travelChart c j else Dᶜ
      scale := fun i => if i then (step j)⁻¹ else 1
      positive := ?_
      measurable_source := ?_
      measurable_target := ?_
      radial := ?_
      pullback := ?_
      disjoint_source := ?_
      disjoint_target := ?_
      covers := ?_
      image := ?_ }
  · intro i
    cases i
    · exact zero_lt_one
    · exact inv_pos.mpr (step_pos j)
  · intro i
    cases i
    · exact (orbit_measurable c j).compl
    · exact orbit_measurable c j
  · intro i
    cases i
    · exact (orbit_measurable c j).compl
    · exact (orbit_measurable c j).diff (chart_measurable c j)
  · intro i k l hkl
    cases i
    · exact (orbit_radial c j k l hkl).not
    · exact (orbit_radial c j k l hkl).and (chart_radial c j k l hkl).not
  · intro i k
    cases i
    · change k ∈ Dᶜ ↔ (1 : ℝ) • k ∈ Dᶜ
      rw [one_smul]
    · exact shift_iff c j k
  · intro i k hik
    cases i <;> cases k
    · exact (hik rfl).elim
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact (hik rfl).elim
  · intro i k hik
    cases i <;> cases k
    · exact (hik rfl).elim
    · exact disjoint_compl_left.mono_right sdiff_subset
    · exact disjoint_compl_right.mono_left sdiff_subset
    · exact (hik rfl).elim
  · apply ae_of_all
    intro k
    by_cases hk : k ∈ D
    · exact ⟨true, hk⟩
    · exact ⟨false, hk⟩
  · apply ae_of_all
    intro k
    constructor
    · intro hk
      by_cases hD : k ∈ D
      · exact ⟨true, ⟨hD, hk⟩⟩
      · exact ⟨false, hD⟩
    · rintro ⟨i, hi⟩ hk
      cases i
      · exact hi (chart_subset_orbit c j hk)
      · exact hi.2 hk

end QG.Scalar.Binding.OccupiedChartTiles
