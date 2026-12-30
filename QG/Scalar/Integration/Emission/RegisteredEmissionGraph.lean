import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalEmissionHeads
import QG.Scalar.BlackHoles.Microscopic.Emission.RadialEmissionGraph
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHeadGraph

/-! Ordinary graph control on the actual emission head and mixed shift.
The admitted band and both radial bands fit a common band at each dyad. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH
open Canonical.BindingRanges (emissionPrice)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs physicalLevels physicalLevel_energy completion)
open QG.Scalar.Microscopic.PhysicalSecondColumns (dyad)
open QG.Scalar.Binding.BindingCompletionGraph (OperatorGraphControl paired_head_graph)
open QG.Scalar.Binding.PhysicalBindingShiftGraph (TwoSidedOrdinaryGraph)
open private mass_pos ordinaryEnergy_nonnegative from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private r_one_le energy_fixes_superset from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
open private growth_bound inverse_weight from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHeadGraph

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- An exact admitted energy band at every depth supplies the two head
graphs and both directions of the actual mixed source shift. -/
theorem registeredEmissionGraphs {c : Constants} {x : Realized c}
    {S : PhysicalSources x} (E : FactorInputs S)
    (onDyad : ∀ j, (physicalLevels S true).level 0 j * E.head = E.head * dyad E j)
    {K : ℝ} (hK : 17 ≤ K)
    (hAdmitted : ∀ d j v, x.F.energy.P
      (Icc (c.mass * r j / 10) (c.mass * (K * r j ^ (5 / 3 : ℝ))))
      (E.source.level d (j, true) v) = E.source.level d (j, true) v) :
    OperatorGraphControl x.F.energy E.head ∧
      OperatorGraphControl x.F.energy E.head.adjoint ∧
      TwoSidedOrdinaryGraph (x := x) E.source.shift := by
  let a := c.mass / 10
  let b := c.mass * K
  let l (j : ℕ) := a * r j
  let u (j : ℕ) := b * (r j) ^ 2
  have hm : 0 < c.mass := mass_pos
  have hK₀ : 0 ≤ K := by linarith
  have ha : 0 < a := div_pos hm (by norm_num)
  have hb : 0 ≤ b := mul_nonneg hm.le hK₀
  have hab : a ≤ b := by
    change c.mass / 10 ≤ c.mass * K
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by linarith : (10 : ℝ)⁻¹ ≤ K) hm.le
  have hr (j : ℕ) : 0 ≤ r j := zero_le_one.trans (r_one_le j)
  have hrSq (j : ℕ) : r j ≤ (r j) ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_right (hr j) (r_one_le j)
  have hl (j : ℕ) : 0 ≤ l j := mul_nonneg ha.le (hr j)
  have hlu (j : ℕ) : l j ≤ u j :=
    (mul_le_mul_of_nonneg_right hab (hr j)).trans (mul_le_mul_of_nonneg_left (hrSq j) hb)
  have radial (out : Bool) (d j : ℕ) (v : x.H.E) :
      x.F.energy.P (Icc (l j) (u j)) ((physicalLevels S out).level d j v) =
        (physicalLevels S out).level d j v := by
    apply energy_fixes_superset x measurableSet_Icc measurableSet_Icc ?_ (physicalLevel_energy S out d j v)
    apply Set.Icc_subset_Icc
    · have h : r j / 10 ≤ emissionPrice out j := by
        cases out <;> simp [emissionPrice] <;> linarith [hr j]
      calc
        l j = c.mass * (r j / 10) := by dsimp [l, a]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h hm.le
    · have h : emissionPrice out j + 1 ≤ 17 * r j := by
        cases out <;> simp [emissionPrice] <;> linarith [r_one_le j]
      calc
        _ ≤ c.mass * (17 * r j) := mul_le_mul_of_nonneg_left h hm.le
        _ ≤ c.mass * (K * (r j) ^ 2) := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hK (hr j)).trans (mul_le_mul_of_nonneg_left (hrSq j) hK₀)) hm.le
        _ = u j := by dsimp [u, b]; ring
  have support (i : ℕ × Bool) (d : ℕ) (v : x.H.E) :
      x.F.energy.P (Icc (l i.1) (u i.1)) (E.source.level d i v) = E.source.level d i v := by
    rcases i with ⟨j, out⟩
    cases out
    · rw [E.defectLevel]
      exact radial false d j v
    · apply energy_fixes_superset x measurableSet_Icc measurableSet_Icc ?_ (hAdmitted d j v)
      apply Set.Icc_subset_Icc
      · change c.mass / 10 * r j ≤ c.mass * r j / 10
        ring_nf
        exact le_rfl
      · have hp : (r j) ^ (5 / 3 : ℝ) ≤ (r j) ^ 2 := by
          rw [← Real.rpow_two]
          exact Real.rpow_le_rpow_of_exponent_le (r_one_le j) (by norm_num)
        calc
          _ ≤ c.mass * (K * (r j) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hK₀) hm.le
          _ = u j := by dsimp [u, b]; ring
  have hw : Summable (fun j => (1 + l j) ^ (-4 : ℝ)) := inverse_weight ha
  have hM : 0 < 1 + b / a ^ 2 := by positivity
  have hGrowth (j : ℕ) : 1 + u j ≤ (1 + b / a ^ 2) * (1 + l j) ^ (2 : ℝ) :=
    growth_bound ha hb j
  have hHead : OperatorGraphControl x.F.energy E.head ∧
      OperatorGraphControl x.F.energy E.head.adjoint := by
    refine paired_head_graph E.head E.enclosure E.enclosureProjection (completion E).headFixed
      (dyad E) (fun j => ⟨(QG.Scalar.Microscopic.PhysicalEmissionHeads.dyadLevel_project E.source 0 j).2,
        (QG.Scalar.Microscopic.PhysicalEmissionHeads.dyadLevel_project E.source 0 j).1⟩)
      E.sourceSum l u hl hlu ?_ ?_ hM hGrowth hw
    · intro j
      apply ContinuousLinearMap.ext
      intro v
      change x.F.energy.P (Icc (l j) (u j)) (E.source.level 0 (j, true) v + E.source.level 0 (j, false) v) =
        E.source.level 0 (j, true) v + E.source.level 0 (j, false) v
      rw [map_add, support (j, true), support (j, false)]
    · intro j
      rw [← onDyad j]
      apply ContinuousLinearMap.ext
      intro v
      exact radial true 0 j (E.head v)
  have hwMixed : Summable (fun i : ℕ × Bool => (1 + l i.1) ^ (-4 : ℝ)) := by
    apply (summable_prod_of_nonneg
      (f := fun i : ℕ × Bool => (1 + l i.1) ^ (-4 : ℝ))
      fun i => Real.rpow_nonneg (by linarith [hl i.1]) _).mpr
    refine ⟨fun j => (hasSum_fintype (fun _ : Bool => (1 + l j) ^ (-4 : ℝ))).summable, ?_⟩
    simpa only [tsum_fintype, Fintype.sum_bool] using hw.add hw
  exact ⟨hHead.1, hHead.2,
    QG.Scalar.Binding.BindingShiftGraphBounds.twoSided_of_polynomial_bands E.source x.F.energy
      (ordinaryEnergy_nonnegative x) (fun i => l i.1) (fun i => u i.1)
      (fun i => hl i.1) (fun i => hlu i.1) support hM (fun i => hGrowth i.1) hwMixed⟩

end QG.Scalar.Integration
