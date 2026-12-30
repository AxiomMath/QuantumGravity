import QG.Scalar.Measurements.Laboratory.LabelWidth
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingUpperCover
import QG.Scalar.Laboratory.Controls.HighPackets

/-! A finite cover of the laboratory label band by the actual upper cells. -/

open Filter Set

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel
open private carrier_atTop from QG.Scalar.Laboratory.Controls.HighPackets
open private exists_cell from QG.Scalar.BlackHoles.Binding.Vacancies.BindingUpperCover

set_option autoImplicit false

/-- The upper cells that meet the label band have the required width
and remain within one unit of the band at either end. -/
theorem eventually_labelCells (M : Canonical.RadialDelay.UpperMesh) :
    ∀ᶠ j : ℕ in atTop, ∃ s : Finset ℕ,
      (∀ e ∈ Icc (baseMass j - 1) (baseMass j + 1), ∃ l ∈ s, e ∈ M.cell l) ∧
      (∀ l ∈ s, M.edge (l + 1) - M.edge l ≤ Real.exp (-physicalS j) / 4) ∧
      ∀ l ∈ s, M.cell l ⊆ Icc (baseMass j - 2) (baseMass j + 2) := by
  filter_upwards [eventually_labelWidth M,
    carrier_atTop.eventually_ge_atTop (M.edge 0 + 1)] with j hWidth hStart
  have hCarrier := QG.Scalar.Laboratory.one_le_carrier j
  have hFirst : M.edge 0 ≤ baseMass j - 1 := by
    unfold baseMass
    linarith only [hStart, hCarrier]
  have hHalf : baseMass j / 2 ≤ baseMass j - 1 := by
    unfold baseMass
    linarith only [hCarrier]
  have hExp : Real.exp (-physicalS j) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold physicalS; positivity))
  obtain ⟨n, _, hLast⟩ := exists_lt_of_tendsto_atTop M.unbounded 0 (baseMass j + 1)
  let s := (Finset.range n).filter fun l =>
    M.edge l ≤ baseMass j + 1 ∧ baseMass j - 1 < M.edge (l + 1)
  have hWidthOfMem (l : ℕ) (hl : l ∈ s) :
      M.edge (l + 1) - M.edge l ≤ Real.exp (-physicalS j) / 4 :=
    hWidth l (hHalf.trans (Finset.mem_filter.mp hl).2.2.le)
  refine ⟨s, ?_, hWidthOfMem, ?_⟩
  · intro e he
    obtain ⟨l, hl⟩ := exists_cell M (hFirst.trans he.1)
    have hln : l < n := lt_of_not_ge fun h =>
      (not_lt_of_ge ((M.ordered.monotone h).trans hl.1)) (he.2.trans_lt hLast)
    exact ⟨l, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hln, hl.1.trans he.2, he.1.trans_lt hl.2⟩, hl⟩
  · intro l hl e he
    obtain ⟨_, hLeft, hRight⟩ := Finset.mem_filter.mp hl
    have hCellWidth := hWidthOfMem l hl
    exact ⟨by linarith only [he.1, hRight, hCellWidth, hExp],
      by linarith only [he.2, hLeft, hCellWidth, hExp]⟩

end QG.Scalar.Measurements.Laboratory
