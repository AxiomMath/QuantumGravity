import QG.Scalar.Geometry.Dirichlet.FirstVariationIntegral

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

/-- The diagonal of a function vanishing on the vertical axis has derivative
at the origin given by its continuous horizontal partial derivative. -/
theorem diagonal_hasDerivAt_of_horizontal {B D : ℝ → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hzero : ∀ b, B 0 b = 0) (hD : ContinuousAt (fun q : ℝ × ℝ => D q.1 q.2) (0,0))
    (hpart : ∀ s ∈ Ioo (-ρ) ρ, ∀ b ∈ Ioo (-ρ) ρ, HasDerivAt (fun u => B u b) (D s b) s) :
    HasDerivAt (fun b => B b b) (D 0 0) 0 := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.mem_nhds_iff.mp
    (hD.eventually (Metric.ball_mem_nhds (D 0 0) hε))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ hρ)] with b hb
  have hab : |b| < min δ ρ := by simpa [Metric.mem_ball, Real.dist_eq] using hb
  have hsbound (s : ℝ) (hs : s ∈ uIcc 0 b) : |s| ≤ |b| :=
    abs_le.mpr (uIcc_subset_Icc (by simp [abs_nonneg b]) (abs_le.mp le_rfl) hs)
  have hk (s : ℝ) (hs : s ∈ uIcc 0 b) :
      HasDerivAt (fun u => B u b - u * D 0 0) (D s b - D 0 0) s := by
    have hsr : |s| < ρ := (hsbound s hs).trans_lt (hab.trans_le (min_le_right _ _))
    have hbr : |b| < ρ := hab.trans_le (min_le_right _ _)
    have hlin : HasDerivAt (fun u => u * D 0 0) (D 0 0) s := by
      simpa only [one_mul] using (hasDerivAt_id' s).mul_const (D 0 0)
    exact (hpart s (abs_lt.mp hsr) b (abs_lt.mp hbr)).sub hlin
  have hbound (s : ℝ) (hs : s ∈ uIcc 0 b) : ‖D s b - D 0 0‖ ≤ ε := by
    have hbd : |b| < δ := hab.trans_le (min_le_left _ _)
    have hsd : |s| < δ := (hsbound s hs).trans_lt hbd
    have hq : (s,b) ∈ Metric.ball ((0,0) : ℝ × ℝ) δ := by
      simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using max_lt hsd hbd
    have h := hclose hq
    exact le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq, Real.norm_eq_abs] using h)
  have h := (convex_uIcc 0 b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hk s hs).hasDerivWithinAt) hbound left_mem_uIcc right_mem_uIcc
  simpa only [hzero, sub_zero, zero_mul, smul_eq_mul] using h

end QG.Scalar.Fields
