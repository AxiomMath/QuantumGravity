import QG.Scalar.Integration.Placement.RegisteredCompletionGrowth
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalEmissionHeads
import QG.Scalar.BlackHoles.Microscopic.Emission.RadialEmissionGraph
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHeadGraph

/-! Sharp orders for the physical emission completion. The entire
admitted band suffices for the head. For a shift on the admitted
side we use the finer cut on the unaltered residual packet. -/

noncomputable section
open ContinuousLinearMap Set MeasureTheory

namespace QG.Scalar.Integration.CutGrowth

open ScalarModel ScalarModel.BH
open Canonical.BindingRanges (emissionPrice)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs physicalLevels physicalLevel_energy completion)
open QG.Scalar.Microscopic.PhysicalSecondColumns (dyad)
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
open private scales from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHeadGraph
open private shift_preserves adjoint_preserves from QG.Scalar.BlackHoles.Binding.Vacancies.BindingShiftGraphBounds

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {c : Constants} {x : Realized c} {S : PhysicalSources x}

private theorem radial (S : PhysicalSources x) (out : Bool) (j d : ℕ) (v : x.H.E) :
    x.F.energy.P (Icc (8 * c.mass * r j) (17 * c.mass * r j))
      ((physicalLevels S out).level d j v) = (physicalLevels S out).level d j v := by
  have hm : 0 < c.mass := mass_pos
  have hr := r_one_le j
  refine widen measurableSet_Icc measurableSet_Icc (Icc_subset_Icc ?_ ?_)
    (physicalLevel_energy S out d j v)
  · rw [mul_comm 8, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hm.le
    cases out <;> simp [emissionPrice]
    linarith
  · rw [mul_comm 17, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hm.le
    cases out <;> simp [emissionPrice] <;> linarith

variable (E : FactorInputs S)

/-- Sublevel transport only on the admitted side, at fixed depth and
dyad, with the correction measured in the original Fock space. -/
def AdmittedCut (T : Op x.H) : Prop :=
  ∀ j d, ∀ b ≥ (1 : ℝ), ∀ v, x.F.energy.P (Iic (b - 1)) v = v →
    x.F.energy.P (Iic (51 * b - 1)) ((T - 1 : Op x.H) (E.source.level d (j, true) v)) =
      (T - 1 : Op x.H) (E.source.level d (j, true) v)

theorem mixed (h : AdmittedCut E E.source.shift.toContinuousLinearMap)
    (ha : AdmittedCut E E.source.shift.toContinuousLinearMap.adjoint) :
    ShiftGrowth x.F.energy E.source.shift := by
  have hm : 0 < c.mass := mass_pos
  have band (j d : ℕ) (v : x.H.E) :
      x.F.energy.P (Icc (8 * c.mass * r j) (17 * c.mass * r j))
        (E.source.level d (j, false) v) = E.source.level d (j, false) v := by
    rw [E.defectLevel]
    exact radial S false j d v
  have hC : (1 : ℝ) ≤ 51 := by norm_num
  have hl (j : ℕ) := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hm.le)
    (zero_le_one.trans (r_one_le j))
  have hu (j : ℕ) : 1 + 17 * c.mass * r j ≤ 51 * (1 + 8 * c.mass * r j) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    linarith only [hl j]
  constructor
  · refine of_levels E.source _ E.source.shift_identityOutside hC ?_
    rintro ⟨j, side⟩ d b hb v hv
    cases side
    · exact level_band E.source _ _ d (shift_preserves E.source d (j, false)) (hl j)
        hC (hu j) (band j) v hv
    · rw [Real.rpow_one]
      exact h j d b hb v hv
  · refine of_levels E.source _ E.source.adjoint_identityOutside hC ?_
    rintro ⟨j, side⟩ d b hb v hv
    cases side
    · exact level_band E.source _ _ d (adjoint_preserves E.source d (j, false)) (hl j)
        hC (hu j) (band j) v hv
    · rw [Real.rpow_one]
      exact ha j d b hb v hv

theorem emission (onDyad : ∀ j, (physicalLevels S true).level 0 j * E.head = E.head * dyad E j)
    {K : ℝ} (hK : 17 ≤ K)
    (admitted : ∀ j v, x.F.energy.P
      (Icc (c.mass * r j / 10) (c.mass * (K * r j ^ (5 / 3 : ℝ))))
      (E.source.level 0 (j, true) v) = E.source.level 0 (j, true) v)
    (source : ShiftGrowth x.F.energy E.source.shift) :
    CompletionGrowth x.F.energy (completion E) := by
  have hm : 0 < c.mass := mass_pos
  have ha : 0 < c.mass / 10 := by positivity
  have hb : 0 ≤ c.mass * K := mul_nonneg hm.le (by linarith)
  have hr (j : ℕ) := zero_le_one.trans (r_one_le j)
  have band (out : Bool) (j : ℕ) (v : x.H.E) :
      x.F.energy.P (Icc (c.mass / 10 * r j) (c.mass * K * r j)) ((physicalLevels S out).level 0 j v) =
        (physicalLevels S out).level 0 j v :=
    widen measurableSet_Icc measurableSet_Icc (Icc_subset_Icc
      (mul_le_mul_of_nonneg_right (by linarith : c.mass / 10 ≤ 8 * c.mass) (hr j))
      (mul_le_mul_of_nonneg_right (by rw [mul_comm 17]; exact mul_le_mul_of_nonneg_left hK hm.le) (hr j)))
      (radial S out j 0 v)
  have head : CutGrowth x.F.energy E.head 1 ∧ CutGrowth x.F.energy E.head.adjoint (5/3) := by
    refine paired x.F.energy E.head E.enclosure E.enclosureProjection (completion E).headFixed
      (dyad E) (fun j => ⟨(QG.Scalar.Microscopic.PhysicalEmissionHeads.dyadLevel_project E.source 0 j).2,
        (QG.Scalar.Microscopic.PhysicalEmissionHeads.dyadLevel_project E.source 0 j).1⟩) E.sourceSum ha hb ?_
    intro j
    refine Or.inr ⟨r j, hr j, ?_, ?_⟩
    · apply ContinuousLinearMap.ext
      intro v
      let U := Icc (c.mass / 10 * r j) (c.mass * K * r j ^ (5 / 3 : ℝ))
      change x.F.energy.P U (E.source.level 0 (j, true) v + E.source.level 0 (j, false) v) =
        E.source.level 0 (j, true) v + E.source.level 0 (j, false) v
      rw [map_add, E.defectLevel]
      apply congrArg₂ (· + ·)
      · unfold U
        rw [show c.mass / 10 * r j = c.mass * r j / 10 by ring, mul_assoc c.mass K]
        exact admitted j v
      · exact widen measurableSet_Icc measurableSet_Icc
          (Icc_subset_Icc le_rfl (mul_le_mul_of_nonneg_left (scales j).1 hb)) (band false j v)
    · rw [← onDyad]
      exact ContinuousLinearMap.ext fun v => band true j (E.head v)
  exact ⟨head.1, head.2, source, linear_shifts (physicalLevels S true) x.F.energy
    (show 0 < 8 * c.mass by positivity) (show 0 ≤ 17 * c.mass by positivity) r hr (radial S true)⟩

end QG.Scalar.Integration.CutGrowth
