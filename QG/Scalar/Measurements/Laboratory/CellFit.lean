import QG.Scalar.Measurements.Laboratory.CellCut
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingBandGraph

/-! Cell retention implies the announced prior kinetic fit. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Measurements.Laboratory.Request

open ScalarModel Recognition
open Canonical.RadialDelay (UpperMesh)

set_option autoImplicit false

/-- Transport from the compressed clock to the ordinary kinetic graph
when the unitary sends each column into the matching upper cell. -/
theorem priorFit_of_cells {c : Constants} {x : Realized c} {j : ℕ}
    (R : Request x.H j) {P : Op x.H} (hp : IsStarProjection P)
    {M : UpperMesh} (s : Bins M j) (T : Unitary x.H x.H)
    (h : ∀ l ∈ s.cells, ∀ v,
      (QG.Scalar.Binding.normalizedOrdinaryKinetic x).P (M.cell l) (T (R.piece hp M l v)) =
        T (R.piece hp M l v)) :
    R.PriorFit c x.F.energy T P := by
  intro v
  let S := R.clockSpectrum hp
  let z := Lab.compressed j P R.kernel (P v)
  have hTests := compressed_tests hp R.bounded
  have hGraph : Graph S.operator (P v) z := hTests.1 _
  have hCut : S.P (Icc (baseMass j - 1) (baseMass j + 1)) (P v) = P v := by
    rw [show S.P (Icc (baseMass j - 1) (baseMass j + 1)) = 1 from hTests.2.1, one_apply_eq_self]
  obtain ⟨y, hy, hError⟩ := cell_comparison M S (QG.Scalar.Binding.normalizedOrdinaryKinetic x) T
    measurableSet_Icc s.cells s.cover (by positivity) s.narrow hCut (fun l hl => h l hl v) hGraph
  have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  refine ⟨c.mass • y, (QG.Scalar.Binding.normalizedOrdinaryKinetic_graph x _ _).mp ?_, ?_⟩
  · simpa only [smul_smul, inv_mul_cancel₀ hMass.ne', one_smul] using hy
  · change ‖c.mass • y - c.mass • T z‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hMass.le]
    have hWidth : Real.exp (-physicalS j) / 4 ≤ Real.exp (-physicalS j) :=
      div_le_self (Real.exp_nonneg _) (by norm_num)
    calc
      _ ≤ c.mass * (Real.exp (-physicalS j) / 4 * ‖P v‖) :=
        mul_le_mul_of_nonneg_left hError hMass.le
      _ ≤ c.mass * (Real.exp (-physicalS j) * ‖P v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hWidth (norm_nonneg _)) hMass.le
      _ = _ := (mul_assoc _ _ _).symm

end QG.Scalar.Measurements.Laboratory.Request
