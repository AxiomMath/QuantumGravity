import QG.Approximation.Symbols.Isolation

/-! Two large balancing slots and the remaining horizontal slots. The attenuation argument uses only powers at squared polar angles strictly between zero and one. -/

noncomputable section
open Set Finset NormedSpace
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel

def horizontal (x : ℝ) : Space3 := Real.sqrt x • axis 0 + Real.sqrt (1-x) • axis 1

theorem dot_axis (x : Space3) (j : Axis) : ⟪x,axis j⟫_ℝ = x j := by
  simp [axis,EuclideanSpace.inner_single_right]

theorem horizontal_dot (x y : ℝ) :
    ⟪horizontal x,horizontal y⟫_ℝ =
      Real.sqrt x * Real.sqrt y + Real.sqrt (1-x) * Real.sqrt (1-y) := by
  rw [horizontal,horizontal,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    dot_axis,dot_axis]
  simp [axis]
  ring

theorem horizontal_unit {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : ‖horizontal x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,horizontal_dot,← sq,← sq,
    Real.sq_sqrt hx.1.le,Real.sq_sqrt (by linarith [hx.2])]
  ring

theorem horizontal_pos {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    0 < ⟪horizontal x,horizontal y⟫_ℝ := by
  rw [horizontal_dot]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (Real.sqrt_pos.mpr hx.1) (Real.sqrt_pos.mpr hy.1)) (by positivity)

theorem horizontal_plane (x : ℝ) : ⟪horizontal x,axis 2⟫_ℝ = 0 := by
  rw [dot_axis]
  simp [horizontal,axis]

theorem horizontal_angle {D : Direction} (hD : D.pole = axis 0)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) {r : ℝ} (hr : 0 < r) :
    angle D.flow (normalize (r • horizontal x)) = x := by
  have he : ⟪horizontal x,axis 0⟫_ℝ = Real.sqrt x := by
    rw [dot_axis]
    simp [horizontal,axis]
  rw [angle,normalize_smul_of_pos hr,show D.flow.pole = axis 0 from hD,
    NormedSpace.normalize,horizontal_unit hx,inv_one,one_smul,he,Real.sq_sqrt hx.1.le]

theorem axis_direction : ∃ D : Direction, D.pole = axis 0 := by
  obtain ⟨D⟩ := direction_exists
  exact ⟨⟨axis 0,by simp [axis],D.freq,D.independent,D.range⟩,rfl⟩

theorem OverLine.dot {x y x' y' : Space3} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : OverLine x x') (g : OverLine y y') :
    ⟪x,y⟫_ℝ = 0 ↔ ⟪x',y'⟫_ℝ = 0 := by
  obtain ⟨r,rfl⟩ := h
  obtain ⟨s,rfl⟩ := g
  have hr : r ≠ 0 := fun h => hx (by rw [h,zero_smul])
  have hs : s ≠ 0 := fun h => hy (by rw [h,zero_smul])
  simp [real_inner_smul_left,real_inner_smul_right,hr,hs]

theorem not_line_of_perp {x y : Space3} (hx : x ≠ 0) (h : ⟪x,y⟫_ℝ = 0) :
    ¬ OverLine x y := by
  rintro ⟨r,hr⟩
  have he : ⟪x,x⟫_ℝ = 0 := by
    conv => lhs; rhs; rw [hr]
    rw [real_inner_smul_right,h,mul_zero]
  exact hx (inner_self_eq_zero.mp he)

end QG.Approximation
