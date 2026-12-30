import QG.Scalar.BlackHoles.Binding.Vacancies.BindingUpperGraph

/-! Graph comparison for two spectra with a common finite cell decomposition. -/

noncomputable section

open MeasureTheory Set
open QG.ScalarModel QG.Recognition QG.Spectral

namespace QG.Scalar.Measurements.Laboratory

open private sum_cells center remainder remainder_bound cells_graph from
  QG.Scalar.BlackHoles.Binding.Vacancies.BindingUpperGraph

set_option autoImplicit false

/-- A unitary that preserves the cell of each projected source column
approximates graph transfer to the target spectrum within the cell width. -/
theorem cell_comparison {H : Hilbert} (M : Canonical.RadialDelay.UpperMesh)
    (A B : Spectrum H) (T : Unitary H H) {I : Set ℝ} (hI : MeasurableSet I)
    (s : Finset ℕ) (hc : ∀ e ∈ I, ∃ j ∈ s, e ∈ M.cell j) {ε : ℝ} (hε : 0 ≤ ε)
    (hw : ∀ j ∈ s, M.edge (j+1) - M.edge j ≤ ε) {v z : H.E} (hv : A.P I v = v)
    (hT : ∀ j ∈ s, B.P (M.cell j) (T (A.P (M.cell j) v)) = T (A.P (M.cell j) v))
    (hz : Graph A.operator v z) :
    ∃ y, Graph B.operator (T v) y ∧ ‖y - T z‖ ≤ ε * ‖v‖ := by
  obtain ⟨hf, hA⟩ := remainder_bound M A s hε hw
  have hB := (remainder_bound M B s hε hw).2
  let u (j : ℕ) := A.P (M.cell j) v
  have hu (j : ℕ) (_ : j ∈ s) : A.P (M.cell j) (u j) = u j := by
    change (A.P (M.cell j) * A.P (M.cell j)) v = _
    rw [← A.inter (M.cell j) (M.cell j) measurableSet_Ico measurableSet_Ico, inter_self]
  have hsum : ∑ j ∈ s, u j = v := sum_cells M A s hI hc hv
  have hSource := cells_graph M A hf u hu
  have hTarget := cells_graph M B hf (fun j => T (u j)) hT
  rw [hsum] at hSource
  have hCenter (j : ℕ) : center M j • T (u j) = T (center M j • u j) := by
    rw [← Complex.coe_smul (center M j) (u j), map_smul, Complex.coe_smul]
  simp_rw [hCenter, ← map_sum, hsum] at hTarget
  refine ⟨_, hTarget, ?_⟩
  rw [graphUnique hz hSource, map_add, add_sub_add_right_eq_sub]
  let RA := A.bounded (remainder M s)
  let RB := B.bounded (remainder M s)
  change ‖RB (T v) - T (RA v)‖ ≤ ε * ‖v‖
  calc
    _ ≤ ‖RB (T v)‖ + ‖T (RA v)‖ := norm_sub_le _ _
    _ ≤ ‖RB‖ * ‖v‖ + ‖RA‖ * ‖v‖ := by
      rw [T.norm_map]
      exact add_le_add (by simpa only [T.norm_map] using RB.le_opNorm (T v)) (RA.le_opNorm v)
    _ ≤ _ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by dsimp [RA, RB]; linarith only [hA, hB]) (norm_nonneg _)

end QG.Scalar.Measurements.Laboratory
