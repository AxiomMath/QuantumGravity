import QG.Spectral.Displacement

/-! Graph balls on a fixed upper spectral band. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Recognition QG.Spectral Set

set_option autoImplicit false

/-- Vectors fixed by the upper spectral projection whose power graph
output has norm at most one. -/
def newtonGraphBall {H : Hilbert} (E : Spectrum H) (p r : ℝ) : Set H.E :=
  {v | E.P (Iic r) v = v ∧ E.graphBound p v 1}

/-- The upper-band graph unit ball contains zero and is closed and convex. -/
theorem newton_graph_ball {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative)
    {p : ℝ} (hp : 0 ≤ p) (r : ℝ) :
    (newtonGraphBall E p r).Nonempty ∧ IsClosed (newtonGraphBall E p r) ∧
      Convex ℝ (newtonGraphBall E p r) := by
  refine ⟨⟨0, ?_⟩, ?_⟩
  · exact ⟨map_zero _, 0, graphMem.mpr ((E.power p).graph.zero_mem), by simp⟩
  let D := (E.P (Iic r)).restrictScalars ℝ - ContinuousLinearMap.id ℝ H.E
  let cuts (n : {n : ℕ // 0 < n}) : Set H.E :=
    displacementPowerCut E p n ⁻¹' Metric.closedBall 0 1
  have hSet : newtonGraphBall E p r = (D.toLinearMap.ker : Set H.E) ∩ ⋂ n, cuts n := by
    ext v
    have hFixed : v ∈ (D.toLinearMap.ker : Set H.E) ↔ E.P (Iic r) v = v := by
      change E.P (Iic r) v - v = 0 ↔ _
      exact sub_eq_zero
    change (E.P (Iic r) v = v ∧ E.graphBound p v 1) ↔
      v ∈ (D.toLinearMap.ker : Set H.E) ∩ ⋂ n, cuts n
    rw [mem_inter_iff, hFixed, mem_iInter]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨w, hw, hwNorm⟩ n
      exact mem_closedBall_zero_iff.mpr
        ((displacementPowerCut_norm_le E hE hp n hw).trans hwNorm)
    · intro h
      exact graphBound_of_displacementPowerCuts E hE hp v fun n hn =>
        mem_closedBall_zero_iff.mp (h ⟨n, hn⟩)
  rw [hSet]
  exact ⟨D.isClosed_ker.inter (isClosed_iInter fun n =>
      Metric.isClosed_closedBall.preimage (displacementPowerCut E p n).continuous),
    D.toLinearMap.ker.convex.inter (convex_iInter fun n =>
      (convex_closedBall (0 : H.E) 1).linear_preimage
        ((displacementPowerCut E p n).restrictScalars ℝ).toLinearMap)⟩

/-- Positive rescaling of the input divides the graph norm by the same
factor and preserves the projection equation. -/
theorem newton_graph_ball_scale {H : Hilbert} (E : Spectrum H) (p r : ℝ)
    {a : ℝ} (ha : 0 < a) (v : H.E) :
    a⁻¹ • v ∈ newtonGraphBall E p r ↔ E.P (Iic r) v = v ∧ E.graphBound p v a := by
  have hSmul (c : ℝ) {x y : H.E} (h : Graph (E.power p) x y) :
      Graph (E.power p) (c • x) (c • y) :=
    graphMem.mpr (((E.power p).graph.restrictScalars ℝ).smul_mem c (graphMem.mp h))
  have hCancel : a • (a⁻¹ • v) = v := by rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  constructor
  · rintro ⟨hProj, y, hy, hyNorm⟩
    refine ⟨?_, a • y, ?_, ?_⟩
    · rw [← hCancel, ContinuousLinearMap.map_smul_of_tower, hProj]
    · simpa only [hCancel] using hSmul a hy
    · rw [norm_smul, Real.norm_of_nonneg ha.le]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hyNorm ha.le
  · rintro ⟨hProj, y, hy, hyNorm⟩
    refine ⟨?_, a⁻¹ • y, hSmul _ hy, ?_⟩
    · rw [ContinuousLinearMap.map_smul_of_tower, hProj]
    · have haInv := inv_nonneg.mpr ha.le
      rw [norm_smul, Real.norm_of_nonneg haInv]
      exact (mul_le_mul_of_nonneg_left hyNorm haInv).trans_eq (inv_mul_cancel₀ ha.ne')

end QG.Scalar.Laboratory
