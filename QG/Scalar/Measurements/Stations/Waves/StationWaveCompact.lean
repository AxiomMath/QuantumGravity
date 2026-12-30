import QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

/-! Uniform coefficient and time-derivative bounds on a compact wave patch. -/

open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A single bound controls the positive regular coefficient, its inverse,
the radius and all indicated time derivatives on `K`. -/
theorem stationWaveCompact {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {u v : ℝ × ℝ → ℝ} {d : ℕ}
    (hu : ∀ p ∈ K, ContDiffAt ℝ (↑(d+1) : WithTop ℕ∞) u p)
    (hv : ∀ p ∈ K, ContDiffAt ℝ (↑(d+1) : WithTop ℕ∞) v p)
    (hk : ∀ p ∈ K, 0 < 1+p.2^2*u p) {A : ℝ} (hA : 0 < A) :
    ∃ B ≥ (1:ℝ), B⁻¹ ≤ A ∧ ∀ p ∈ K, p.2 ≤ B ∧
      B⁻¹ ≤ 1+p.2^2*u p ∧ 1+p.2^2*u p ≤ B ∧
      ∀ j ≤ d+1, |stationWaveTime u j p| ≤ B ∧ |stationWaveTime v j p| ≤ B := by
  let k (p : ℝ × ℝ) := 1 + p.2 ^ 2 * u p
  have huc : ContinuousOn u K := fun p hp => (hu p hp).continuousAt.continuousWithinAt
  have hkc : ContinuousOn k K := continuousOn_const.add ((continuous_snd.continuousOn.pow 2).mul huc)
  have hki : ContinuousOn (fun p => (k p)⁻¹) K := hkc.inv₀ (fun p hp => (hk p hp).ne')
  have htime {Y : ℝ × ℝ → ℝ} (hY : ∀ p ∈ K, ContDiffAt ℝ (↑(d+1) : WithTop ℕ∞) Y p)
      {j : ℕ} (hj : j ≤ d+1) : ContinuousOn (stationWaveTime Y j) K := by
    intro p hp
    have horder : (↑(0+j) : WithTop ℕ∞) ≤ (↑(d+1) : WithTop ℕ∞) := by
      rw [Nat.zero_add]
      exact_mod_cast hj
    exact (stationWaveTime_regular j 0 ((hY p hp).of_le horder)).continuousAt.continuousWithinAt
  let jetSize (p : ℝ × ℝ) (j : ℕ) := |stationWaveTime u j p| + |stationWaveTime v j p|
  let jetSum (p : ℝ × ℝ) := ∑ j ∈ Finset.range (d+2), jetSize p j
  have hsum : ContinuousOn jetSum K := by
    apply continuousOn_finsetSum
    intro j hj
    have hj' : j ≤ d+1 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact (continuous_abs.comp_continuousOn (htime hu hj')).add
      (continuous_abs.comp_continuousOn (htime hv hj'))
  let bound (p : ℝ × ℝ) := max p.2 (max (k p) (max (k p)⁻¹ (jetSum p)))
  have hrc : ContinuousOn (fun p : ℝ × ℝ => p.2) K := continuous_snd.continuousOn
  have hbound : ContinuousOn bound K := hrc.sup (hkc.sup (hki.sup hsum))
  obtain ⟨C, hC⟩ := hK.bddAbove_image hbound
  let B := max (max 1 A⁻¹) C
  refine ⟨B, (le_max_left _ _).trans (le_max_left _ _),
    inv_le_of_inv_le₀ hA ((le_max_right _ _).trans (le_max_left _ _)), ?_⟩
  intro p hp
  have hpB : bound p ≤ B := (hC (Set.mem_image_of_mem bound hp)).trans (le_max_right _ _)
  obtain ⟨hr, hrest⟩ := max_le_iff.mp hpB
  obtain ⟨hku, hrest⟩ := max_le_iff.mp hrest
  obtain ⟨hkl, hjet⟩ := max_le_iff.mp hrest
  refine ⟨hr, inv_le_of_inv_le₀ (hk p hp) hkl, hku, ?_⟩
  intro j hj
  have hj' : j ∈ Finset.range (d+2) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hjSum : jetSize p j ≤ jetSum p :=
    Finset.single_le_sum (f := jetSize p) (fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hj'
  have hjB := hjSum.trans hjet
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hjB,
    (le_add_of_nonneg_left (abs_nonneg _)).trans hjB⟩


end QG.Scalar.Measurements.Stations
