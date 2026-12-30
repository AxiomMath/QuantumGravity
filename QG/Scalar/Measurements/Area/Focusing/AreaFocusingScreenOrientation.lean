import QG.Scalar.Measurements.Area.Focusing.AreaFocusingDividedGeometry

/-! Orientation of the actual padded affine Jacobi matrix past the vertex. -/

noncomputable section

open Filter Set Matrix Metric QG.ScalarModel QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Laboratory

open private divided_screen_det from QG.Scalar.Measurements.Area.Focusing.AreaFocusingDividedGeometry

/-- The divided affine Jacobi columns have vertex value (P). Tangency
and continuity carry this positive orientation through the nondegenerate
positive affine slab, with the physical Gram determinant as the criterion. -/
theorem affineScreen_det_pos_of_divided_launch (n : Angle) {M D : ℝ → Mat3}
    {b : ℝ} (hD : ContinuousOn D (Icc 0 b)) (hLaunch : D 0 = Project n.val)
    (hTang : ∀ t ∈ Ioc 0 b, Project n.val * D t = D t)
    (hM : ∀ t ∈ Ioc 0 b, M t = t • D t + (1-Project n.val))
    (hGram : ∀ t ∈ Ioc 0 b, 0 < ((M t)ᵀ * M t).det) :
    ∀ t ∈ Ioc 0 b, 0 < (M t).det := by
  let P := Project n.val
  let d (s : ℝ) := (D s + (1-P)).det
  have hDet : Continuous (Matrix.det : Mat3 → ℝ) := continuous_id.matrix_det
  have hCont : ContinuousOn d (Icc 0 b) :=
    hDet.comp_continuousOn (hD.add (continuousOn_const (c := (1-P))))
  have hStart : d 0 = 1 := by simp [d,hLaunch,P]
  have hFact (s : ℝ) (hs : s ∈ Ioc 0 b) : (M s).det = s^2 * d s := by
    have hS := Real.sqrt_pos.mpr hs.1
    have hRoot := divided_screen_det n hS (hTang s hs)
    have hSq := Real.sq_sqrt hs.1.le
    have hFourth : Real.sqrt s ^ 4 = s^2 := by
      rw [show (4 : ℕ) = 2*2 by decide, pow_mul, hSq]
    rw [hM s hs]
    simpa only [hSq,hFourth,d,P,add_sub_assoc] using hRoot
  have hNonzero (s : ℝ) (hs : s ∈ Icc 0 b) : d s ≠ 0 := by
    rcases hs.1.eq_or_lt with h0 | hp
    · rw [← h0,hStart]; norm_num
    · have h := hGram s ⟨hp,hs.2⟩
      intro hZ
      rw [Matrix.det_mul, Matrix.det_transpose, hFact s ⟨hp,hs.2⟩, hZ, mul_zero] at h
      norm_num at h
  intro t ht
  have hd : 0 < d t := by
    by_contra! le0
    obtain ⟨s,hs,hZ⟩ := intermediate_value_Icc' ht.1.le
      (hCont.mono (Icc_subset_Icc_right ht.2)) (show (0 : ℝ) ∈ Icc (d t) (d 0) from ⟨le0,by rw [hStart]; norm_num⟩)
    exact hNonzero s ⟨hs.1,hs.2.trans ht.2⟩ hZ
  rw [hFact t ht]
  exact mul_pos (pow_pos ht.1 _) hd

end QG.Scalar.Laboratory
