import QG.Canonical.Scattering

/-! Finite half-open subdivisions of the coarse energy intervals. -/

noncomputable section
namespace QG.Scalar.Scattering

structure Subdivision (l u δ : ℝ) where
  count : ℕ
  positive : 0 < count
  point : ℕ → ℝ
  start : point 0 = l
  stop : point count = u
  mono : StrictMono point
  small : ∀ j < count, point (j + 1) - point j ≤ δ

/-- Divide the interval into equal cells of width at most the prescribed bound. -/
def subdivision (l u δ : ℝ) (h : l < u) (hd : 0 < δ) : Subdivision l u δ := by
  let N : ℕ := ⌈(u - l) / δ⌉₊
  have hN : 0 < N := Nat.ceil_pos.mpr (div_pos (sub_pos.mpr h) hd)
  have hNreal : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let width : ℝ := (u - l) / (N : ℝ)
  have hwidth : 0 < width := div_pos (sub_pos.mpr h) hNreal
  have hwidth_le : width ≤ δ := by
    have hceil : (u - l) / δ ≤ (N : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀ hNreal).mpr (by simpa only [mul_comm] using (div_le_iff₀ hd).mp hceil)
  refine ⟨N, hN, fun j => l + width * j, ?_, ?_, ?_, ?_⟩
  · simp
  · change l + (u - l) / (N : ℝ) * (N : ℝ) = u
    rw [div_mul_cancel₀ _ hNreal.ne']
    ring
  · intro i j hij
    have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    exact add_lt_add_right (mul_lt_mul_of_pos_left hij' hwidth) _
  · intro j _
    rw [show l + width * (↑(j + 1) : ℝ) - (l + width * (j : ℝ)) = width by
      push_cast
      ring]
    exact hwidth_le

theorem Subdivision.covers {l u δ : ℝ} (s : Subdivision l u δ) {x : ℝ}
    (hx : x ∈ Set.Ico l u) :
    ∃ j : Fin s.count, x ∈ Set.Ico (s.point j.val) (s.point (j.val + 1)) := by
  have hx' : x ∈ Set.Ico (s.point 0) (s.point s.count) := by
    simpa only [s.start, s.stop] using hx
  have hcover := Ico_subset_biUnion_Ico s.count s.point hx'
  simp only [Set.mem_iUnion, Finset.mem_range] at hcover
  obtain ⟨j, hj, hxj⟩ := hcover
  exact ⟨⟨j, hj⟩, hxj⟩

theorem Subdivision.disjoint {l u δ : ℝ} (s : Subdivision l u δ) {i j : Fin s.count}
    (hij : i ≠ j) :
    Disjoint (Set.Ico (s.point i.val) (s.point (i.val + 1)))
      (Set.Ico (s.point j.val) (s.point (j.val + 1))) := by
  rw [Set.disjoint_left]
  intro x hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hend : s.point (i.val + 1) ≤ s.point j.val :=
      s.mono.monotone (Nat.succ_le_of_lt (show i.val < j.val from hlt))
    exact (hi.2.trans_le hend).not_ge hj.1
  · have hend : s.point (j.val + 1) ≤ s.point i.val :=
      s.mono.monotone (Nat.succ_le_of_lt (show j.val < i.val from hgt))
    exact (hj.2.trans_le hend).not_ge hi.1

theorem Subdivision.subset {l u δ : ℝ} (s : Subdivision l u δ) (j : Fin s.count) :
    Set.Ico (s.point j.val) (s.point (j.val + 1)) ⊆ Set.Ico l u := by
  apply Set.Ico_subset_Ico
  · exact s.start.symm.le.trans (s.mono.monotone (Nat.zero_le _))
  · exact (s.mono.monotone (Nat.succ_le_of_lt j.isLt)).trans s.stop.le

end QG.Scalar.Scattering
