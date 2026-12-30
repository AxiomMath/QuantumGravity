import QG.Scalar.Laboratory.Dials.LabTrianglePose
import QG.Boson.Motion.Continuity

/-! Matrix continuity on the Gram domain and calibration at the installed centres. -/

noncomputable section
open Filter Set Matrix
open scoped Topology InnerProductSpace
namespace QG.Scalar.Laboratory.LabTriangle

open QG.ScalarModel QG.ScalarModel.Lab QG.Boson

private theorem axis_norm (i : Axis) : ‖axis i‖ = 1 := by simp [axis]

theorem centres_zero : centres 0 = 0 := by norm_num [centres]

private theorem centre_edge_first : edge centres false = axis 0 := by norm_num [edge, centres]
private theorem centre_edge_second : edge centres true = axis 1 := by norm_num [edge, centres]

private theorem axis_inner : ⟪axis 0, axis 1⟫_ℝ = 0 := by
  simp [axis, EuclideanSpace.inner_single_left]

theorem gram_centres : gram centres = ![1, 1, 0] := by
  ext i
  fin_cases i <;> norm_num [Lab.gram, centre_edge_first, centre_edge_second, axis_norm, axis_inner]

theorem centres_good : centres ∈ good := by
  change 0 < determinant (gram centres)
  rw [gram_centres]
  norm_num [determinant]

private theorem first_centres : first centres = axis 0 := by
  simp [first, centre_edge_first, axis_norm]

private theorem second_centres : second centres = axis 1 := by
  simp [second, residual, first_centres, centre_edge_second, axis_inner, axis_norm]

private theorem third_centres : third centres = axis 2 := by
  rw [third, first_centres, second_centres]
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i <;> norm_num [cross_apply, axis, EuclideanSpace.single, Pi.single_apply]

theorem frame_centres : frame centres = 1 := by
  ext i j
  change frameAxis centres j i = (1 : Mat3) i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frameAxis, first_centres, second_centres, third_centres, axis,
      PiLp.single_apply, Matrix.one_apply]

private theorem lorentz_ext {A B : Lorentz} (h : A.L = B.L) : A = B := by
  rcases A with ⟨L, _, _, _⟩
  rcases B with ⟨M, _, _, _⟩
  cases h
  rfl

theorem pose_centres : triangle.pose centres = identityBoost := by
  apply lorentz_ext
  apply LinearEquiv.ext
  intro p
  change (pose centres).L p = _
  rw [pose_on_good centres_good, frame_centres, Matrix.toLpLin_one]
  rfl

theorem cutoff_one_near_centres : ∀ᶠ X in 𝓝 centres, triangle.ζ (gram X) = 1 := by
  have h := gram_continuous.continuousAt (x := centres)
  rw [ContinuousAt, gram_centres] at h
  exact h.eventually cutoff_one_near

private theorem third_continuousOn : ContinuousOn third good := by
  apply (PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  have firstCoord (j : Axis) : ContinuousOn (fun X => first X j) good :=
    (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) j).comp_continuousOn first_continuousOn
  have secondCoord (j : Axis) : ContinuousOn (fun X => second X j) good :=
    (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) j).comp_continuousOn second_continuousOn
  fin_cases i <;>
    exact (firstCoord _ |>.mul (secondCoord _)).sub (firstCoord _ |>.mul (secondCoord _))

private theorem frameAxis_continuousOn (j : Axis) : ContinuousOn (fun X => frameAxis X j) good := by
  fin_cases j
  · exact first_continuousOn
  · exact second_continuousOn
  · exact third_continuousOn

private theorem frame_continuousOn : ContinuousOn frame good := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  exact (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) i).comp_continuousOn
    (frameAxis_continuousOn j)

/-- Continuous-linear dependence of the spatial block on all matrix entries. -/
private def spatialBlock : Mat3 →ₗ[ℝ] (Four →L[ℝ] Four) where
  toFun g := (((0 : ℝ →ₗ[ℝ] ℝ).prodMap g.toEuclideanLin).toContinuousLinearMap)
  map_add' g h := by
    apply ContinuousLinearMap.ext
    intro p
    simp [map_add, Prod.mk_add_mk]
  map_smul' a g := by
    apply ContinuousLinearMap.ext
    intro p
    simp [map_smul, Prod.smul_mk]

private def timeBlock : Four →L[ℝ] Four :=
  ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (0 : Space3 →ₗ[ℝ] Space3)).toContinuousLinearMap

theorem pose_matrix_continuousOn : ContinuousOn (boostMatrix ∘ triangle.pose) good := by
  have h : ContinuousOn (fun X => timeBlock + spatialBlock (frame X)) good :=
    continuousOn_const.add (spatialBlock.continuous_of_finiteDimensional.comp_continuousOn
      frame_continuousOn)
  refine h.congr fun X hX => ?_
  apply ContinuousLinearMap.ext
  intro p
  change (pose X).L p = _
  rw [pose_on_good hX]
  change (p.1, (frame X).toEuclideanLin p.2) =
    (p.1 + 0, 0 + (frame X).toEuclideanLin p.2)
  rw [add_zero, zero_add]

theorem pose_matrix_continuousAt_centres : ContinuousAt (boostMatrix ∘ triangle.pose) centres :=
  pose_matrix_continuousOn.continuousAt (good_open.mem_nhds centres_good)

end QG.Scalar.Laboratory.LabTriangle
