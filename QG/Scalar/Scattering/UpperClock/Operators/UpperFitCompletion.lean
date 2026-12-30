import QG.Scalar.Scattering.UpperClock.Operators.UpperFitPolar

/-! Completion identities for the upper cell polar. -/

noncomputable section
open Set Filter
open scoped Topology

namespace QG.Canonical.UpperClock
open ScalarModel Recognition

variable {H : Hilbert}

private theorem mul_initial_of_projection {L Q : Op H}
    (hQ : CellFrame.IsProjection Q) (h : star L * L = Q) :
    L * Q = L := by
  let T := L - L * Q
  have hT : star T * T = 0 := by
    calc
      _ = star L * L - (star L * L) * Q -
          (Q * (star L * L) - Q * (star L * L) * Q) := by
        dsimp only [T]
        rw [star_sub, star_mul, hQ.1.star_eq]
        noncomm_ring
      _ = 0 := by simp [h, hQ.2]
  have hn : ‖T‖ * ‖T‖ = 0 := by
    rw [← ContinuousLinearMap.norm_adjoint_comp_self]
    change ‖star T * T‖ = 0
    rw [hT, norm_zero]
  exact (sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hn).elim id id))).symm

private theorem finalProjection_of_initial {L Q : Op H}
    (hQ : CellFrame.IsProjection Q) (h : star L * L = Q) :
    CellFrame.IsProjection (L * star L) := by
  refine ⟨?_, ?_⟩
  · change star (L * star L) = L * star L
    rw [star_mul, star_star]
  · calc
      _ = (L * (star L * L)) * star L := by simp only [mul_assoc]
      _ = _ := by rw [h, mul_initial_of_projection hQ h]

/-- The final space of the physical polar is a closed projection in the
free cell. On the cut input the polar has its exact initial metric. -/
theorem fittedPartial_spaces (X Z : Op H) (hX : CellFrame.IsProjection X)
    (hZ : CellFrame.IsProjection Z) {a : ℝ} (ha : 0 < a) :
    let Q := goodOverlap X Z hX hZ a
    let L := fittedPartial X Z hX hZ a
    let P := L * L.adjoint
    L * Q = L ∧ CellFrame.IsProjection P ∧ Z * P = P ∧ P * L = L := by
  dsimp only
  let Q := goodOverlap X Z hX hZ a
  let L := fittedPartial X Z hX hZ a
  have hQ := goodOverlap_projection X Z hX hZ a
  have h : star L * L = Q := fittedPartial_initial X Z hX hZ ha
  refine ⟨mul_initial_of_projection hQ h, finalProjection_of_initial hQ h, ?_, ?_⟩
  · rw [← mul_assoc, fittedPartial_final_le X Z hX hZ a]
  · change (L * star L) * L = L
    rw [mul_assoc, h, mul_initial_of_projection hQ h]

private theorem projection_norm_le_one {P : Op H} (hP : CellFrame.IsProjection P) :
    ‖P‖ ≤ 1 := by
  have hs : ‖P‖ * ‖P‖ = ‖P‖ := by
    rw [← ContinuousLinearMap.norm_adjoint_comp_self,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hP.1]
    change ‖P * P‖ = _
    rw [hP.2]
  by_contra! h
  nlinarith [mul_lt_mul_of_pos_right h (zero_lt_one.trans h)]

/-- The norm of the retained polar is at most one, including on the
zero-dimensional overlap fibre. -/
theorem fittedPartial_norm_le (X Z : Op H) (hX : CellFrame.IsProjection X)
    (hZ : CellFrame.IsProjection Z) {a : ℝ} (ha : 0 < a) :
    ‖fittedPartial X Z hX hZ a‖ ≤ 1 := by
  let L := fittedPartial X Z hX hZ a
  have hs : ‖L‖ * ‖L‖ = ‖goodOverlap X Z hX hZ a‖ := by
    rw [← ContinuousLinearMap.norm_adjoint_comp_self]
    change ‖L.adjoint * L‖ = _
    rw [fittedPartial_initial X Z hX hZ ha]
  have hQ := projection_norm_le_one (goodOverlap_projection X Z hX hZ a)
  change ‖L‖ ≤ 1
  by_contra! h
  nlinarith [mul_lt_mul_of_pos_right h (zero_lt_one.trans h)]

end QG.Canonical.UpperClock
