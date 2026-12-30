import QG.Scalar.BlackHoles.Microscopic.Emission.RadialEmissionFactor
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingCompletionGraph

/-! Ordinary Fock energy on the exact radial ladders in Volume V. The completed factor uses
these target estimates with the supplied whole-enclosure head and the mixed source shift.
-/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Witness
open QG.Canonical.BindingRanges QG.Scalar.Binding

namespace QG.Scalar.Microscopic.RadialEmissionBank

open PhysicalBindingShiftGraph (TwoSidedOrdinaryGraph vacancy_fixes_energy)
open BindingCompletionGraph (OperatorGraphControl completion_graph)
open private mass_pos graph_of_bands summable_inverseSquare inverseSquare_le
  from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

variable {c : Constants} {x : Realized c} (S : PhysicalSources x)

private theorem label_le_price (out : Bool) (j : ℕ) : (j : ℝ) ≤ emissionPrice out j := by
  have h : (j : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast j.lt_two_pow_self.le
  have hp : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
  apply h.trans
  change (2 : ℝ) ^ j ≤ (if out then 16 else 8) * (2 : ℝ) ^ j
  exact le_mul_of_one_le_left hp (by cases out <;> norm_num)

/-- Every depth is localized in its original dimensionful energy strip. -/
theorem physicalLevel_energy (out : Bool) (d j : ℕ) (v : x.H.E) :
    x.F.energy.P (Icc (c.mass * emissionPrice out j) (c.mass * (emissionPrice out j + 1)))
        ((physicalLevels S out).level d j v) = (physicalLevels S out).level d j v :=
  vacancy_fixes_energy (EmissionBanks.depthPatch x (out, j) d) measurableSet_Icc
    (fun _ hd => ⟨mul_le_mul_of_nonneg_left hd.1 mass_pos.le,
      mul_le_mul_of_nonneg_left hd.2.le mass_pos.le⟩) (physicalLevel_reads S out d j v)

/-- Both the forward shift and the adjoint of either physical ladder obey
all polynomial graph orders for the original Fock energy. The constant
at each order is uniform in the label and depth. -/
theorem physicalChain_graph (out : Bool) :
    TwoSidedOrdinaryGraph (x := x) (physicalLevels S out).shift := by
  let l (j : ℕ) := c.mass * emissionPrice out j
  let u (j : ℕ) := c.mass * (emissionPrice out j + 1)
  have hm := mass_pos (c := c)
  have hprice (j : ℕ) := (Nat.cast_nonneg (α := ℝ) j).trans (label_le_price out j)
  have hl (j : ℕ) : 0 ≤ l j := mul_nonneg hm.le (hprice j)
  refine graph_of_bands (physicalChain S out) l u hl (fun j => ?_)
    (fun j d v => physicalLevel_energy S out d j v) (C := 1 + c.mass) (k := 2)
    (by linarith) ?_ ?_
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hm.le
  · intro j
    rw [Real.rpow_one]
    calc
      1 + u j = (1 + c.mass) + l j := by dsimp [l, u]; ring
      _ ≤ (1 + c.mass) + (1 + c.mass) * l j :=
        add_le_add le_rfl (le_mul_of_one_le_left (hl j) (le_add_of_nonneg_right hm.le))
      _ = (1 + c.mass) * (1 + l j) := by ring
  · refine (summable_inverseSquare.mul_left ((min 1 c.mass) ^ (-2 : ℝ))).of_nonneg_of_le
      (fun j => Real.rpow_nonneg (by linarith [hl j]) _) ?_
    intro j
    exact inverseSquare_le hm (label_le_price out j)

variable {S}

/-- The original graph controls for the completed unitary follow from the
head and its adjoint on the entire enclosure and from the actual mixed
source shift. The target ladder supplies its own two-sided estimate. -/
theorem factorUnitary_graph (A : FactorInputs S)
    (head : OperatorGraphControl x.F.energy A.head)
    (headAdjoint : OperatorGraphControl x.F.energy A.head.adjoint)
    (source : TwoSidedOrdinaryGraph (x := x) A.source.shift) :
    GraphControl x.F.energy (factorUnitary A) ∧ GraphControl x.F.energy (factorUnitary A).symm :=
  completion_graph (completion A) head headAdjoint source (physicalChain_graph S true)

end QG.Scalar.Microscopic.RadialEmissionBank
