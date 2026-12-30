import QG.Scalar.Integration.ClockLines.RegisteredMarkedReadback

/-! The two signed marked intervals give orthogonal projections on the original joined line. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Recognition
open Canonical.MovingProduct (Cell)
open private right_pull_mul from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedRead

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable (Z : RegisteredClockBlocks)

private def intervalEvent (a : Cell) : Set ℝ :=
  (fun u => (if a.positive then 1 else -1) * clockSpeed Z.s a.dyad * u) ''
    Ioo (4 * r a.dyad * Z.s.h a.dyad) (r a.dyad ^ 4)

private theorem speed_pos (j : ℕ) : 0 < clockSpeed Z.s j := by
  unfold clockSpeed gain
  exact inv_pos.mpr (Real.rpow_pos_of_pos (by unfold r; positivity) _)

private theorem intervalEvent_measurable (a : Cell) : MeasurableSet (Z.intervalEvent a) := by
  have hs : (if a.positive then (1 : ℝ) else -1) ≠ 0 := by
    cases a.positive <;> simp
  exact (measurableEmbedding_mulLeft₀
    (mul_ne_zero hs (Z.speed_pos a.dyad).ne')).measurableSet_image.mpr measurableSet_Ioo

theorem markedInterval_project (a : Cell) : IsStarProjection (Z.markedInterval a) := by
  let S := Z.intervalEvent a
  have hS := Z.intervalEvent_measurable a
  change IsStarProjection ((Z.join a.dyad).right.pull (Z.line.X.P S))
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_⟩
  · change (Z.join a.dyad).right.pull (Z.line.X.P S) * (Z.join a.dyad).right.pull (Z.line.X.P S) =
      (Z.join a.dyad).right.pull (Z.line.X.P S)
    rw [right_pull_mul, ← Z.line.X.inter S S hS hS, inter_self]
  · rw [← pullAdjoint, (Z.line.X.symm S hS).adjoint_eq]

private theorem intervalEvent_sign {a : Cell} {t : ℝ} (ht : t ∈ Z.intervalEvent a) :
    if a.positive then 0 < t else t < 0 := by
  obtain ⟨u, hu, rfl⟩ := ht
  have hh : 0 < Z.s.h a.dyad := (Z.s.slow Z.s.h (by simp)).2.2 a.dyad
  have hr : 0 < r a.dyad := by unfold r; positivity
  have hLower : 0 < 4 * r a.dyad * Z.s.h a.dyad := by positivity
  have hPos := mul_pos (Z.speed_pos a.dyad) (hLower.trans hu.1)
  cases a.positive
  · change (-(1 : ℝ)) * clockSpeed Z.s a.dyad * u < 0
    simpa only [neg_mul, one_mul, neg_lt_zero] using hPos
  · change 0 < (1 : ℝ) * clockSpeed Z.s a.dyad * u
    rwa [one_mul]

private theorem markedInterval_apart (j : ℕ) :
    Z.markedInterval ⟨j, true, false, 0⟩ * Z.markedInterval ⟨j, false, false, 0⟩ = 0 := by
  let a : Cell := ⟨j, true, false, 0⟩
  let b : Cell := ⟨j, false, false, 0⟩
  have hDisjoint : Disjoint (Z.intervalEvent a) (Z.intervalEvent b) := by
    apply disjoint_left.mpr
    intro t ht hs
    have hp : 0 < t := Z.intervalEvent_sign ht
    have hn : t < 0 := Z.intervalEvent_sign hs
    exact (not_lt_of_ge hp.le) hn
  have hEmpty : Z.line.X.P ∅ = 0 :=
    ContinuousLinearMap.ext fun u => (lawZero Z.line.X MeasurableSet.empty u).mp measure_empty
  change (Z.join j).right.pull (Z.line.X.P (Z.intervalEvent a)) *
    (Z.join j).right.pull (Z.line.X.P (Z.intervalEvent b)) = 0
  rw [right_pull_mul, ← Z.line.X.inter _ _ (Z.intervalEvent_measurable a) (Z.intervalEvent_measurable b),
    disjoint_iff_inter_eq_empty.mp hDisjoint, hEmpty, map_zero]

/-- The positive and negative interval readings share one squared budget on the joined block. -/
theorem markedInterval_budget (j : ℕ) (u : (Z.H j).E) :
    ‖Z.markedInterval ⟨j, true, false, 0⟩ u‖ ^ 2 + ‖Z.markedInterval ⟨j, false, false, 0⟩ u‖ ^ 2 ≤
      ‖u‖ ^ 2 := by
  let P := Z.markedInterval ⟨j, true, false, 0⟩
  let Q := Z.markedInterval ⟨j, false, false, 0⟩
  have hP : IsStarProjection P := Z.markedInterval_project _
  have hQ : IsStarProjection Q := Z.markedInterval_project _
  have hPQ : P * Q = 0 := Z.markedInterval_apart j
  have hSum : IsStarProjection (P + Q) := hP.add hQ hPQ
  have hContract : ‖(P + Q) u‖ ≤ ‖u‖ := by
    simpa only [one_mul] using (P + Q).le_of_opNorm_le (hSum.norm_le _) u
  have hZero : P (Q u) = 0 := DFunLike.congr_fun hPQ u
  have hInner : ⟪P u, Q u⟫_ℂ = 0 := by
    simpa only [hP.isSelfAdjoint.adjoint_eq, hZero, inner_zero_right] using P.adjoint_inner_left (Q u) u
  have hSquared : ‖(P + Q) u‖ ^ 2 = ‖P u‖ ^ 2 + ‖Q u‖ ^ 2 := by
    simpa only [add_apply, pow_two] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P u) (Q u) hInner
  change ‖P u‖ ^ 2 + ‖Q u‖ ^ 2 ≤ ‖u‖ ^ 2
  exact hSquared ▸ pow_le_pow_left₀ (norm_nonneg _) hContract 2

end QG.Scalar.Integration.RegisteredClockBlocks
