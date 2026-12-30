import QG.ScalarModel.LabGeometry

noncomputable section

namespace QG.Canonical.Lab
open QG.ScalarModel

/-- The weak slab estimates hold at every spatial point. -/
def GlobalSlab (c : Constants) (z : Development) (I : Set ℝ) (S B ε : ℝ) : Prop :=
  ∀ p : Four, p.1 ∈ I →
    let g := z.1 p
    let N := lapseOf g
    let h := spatialBlock g
    let b := weakScale S
    fieldEq c z.1 z.2 p = 0 ∧ waveGauge z.1 p ∧ h.PosDef ∧ g.det < 0 ∧
    |N - 1| ≤ ε ∧ (∀ i, |shiftOf g i| ≤ ε) ∧
    (∀ i j, |g i j - flat4 i j| ≤ ε ∧ |stress z.1 z.2 p i j| ≤ B * b ^ 2 ∧
      ∀ k, |d4 (fun q => z.1 q i j) k p| ≤ B * b) ∧
    (∀ v : Space3, let q := metricPair g (1, v) (1, v)
                   (‖v‖ ≤ 1 - ε → q ≤ 0) ∧ (q ≤ 0 → ‖v‖ ≤ 1 + ε))

variable {c : Constants} {z : Development} {I : Set ℝ} {S B ε : ℝ}

theorem GlobalSlab.localChart (h : GlobalSlab c z I S B ε) : WeakSlab c z I S B ε :=
  fun p hp _ => h p hp

private theorem timeComponent_bounds (h : GlobalSlab c z I S B ε) {p : Four} (hp : p.1 ∈ I) :
    1 - ε ≤ -z.1 p 0 0 ∧ -z.1 p 0 0 ≤ 1 + ε := by
  obtain ⟨_, _, _, _, _, _, hmetric, _⟩ := h p hp
  have hflat : flat4 0 0 = -1 := by norm_num [flat4, assemble]
  have htt := (hmetric 0 0).1
  rw [hflat] at htt
  obtain ⟨lo, hi⟩ := abs_le.mp htt
  constructor <;> linarith

theorem GlobalSlab.vertical (h : GlobalSlab c z I S B ε) {p : Four}
    (hp : p.1 ∈ I) (hε : ε < 1) : z.1 p 0 0 < 0 := by
  linarith [(timeComponent_bounds h hp).1]

theorem GlobalSlab.clockRate (h : GlobalSlab c z I S B ε) {p : Four}
    (hp : p.1 ∈ I) (hε : ε < 1) :
    0 < (Real.sqrt (-z.1 p 0 0))⁻¹ ∧
    1 / Real.sqrt (1 + ε) ≤ (Real.sqrt (-z.1 p 0 0))⁻¹ ∧
    (Real.sqrt (-z.1 p 0 0))⁻¹ ≤ 1 / Real.sqrt (1 - ε) := by
  obtain ⟨lo, hi⟩ := timeComponent_bounds h hp
  have hLower : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr (sub_pos.mpr hε)
  have hRate : 0 < Real.sqrt (-z.1 p 0 0) := Real.sqrt_pos.mpr (neg_pos.mpr (h.vertical hp hε))
  refine ⟨inv_pos.mpr hRate, ?_, ?_⟩
  · simpa only [one_div] using one_div_le_one_div_of_le hRate (Real.sqrt_le_sqrt hi)
  · simpa only [one_div] using one_div_le_one_div_of_le hLower (Real.sqrt_le_sqrt lo)

end QG.Canonical.Lab
