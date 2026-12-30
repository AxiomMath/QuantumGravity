import QG.Scalar.Laboratory.Dials.LabTriangleCalibration
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Normed

/-! Differentiability of the actual ordered Gram–Schmidt frame at the centres. -/

noncomputable section
open scoped Topology InnerProductSpace Matrix.Norms.Elementwise
namespace QG.Scalar.Laboratory.LabTriangle

open QG.ScalarModel QG.ScalarModel.Lab

private theorem diffEdge (b : Bool) :
    DifferentiableAt ℝ (fun X : Forty => edge X b) centres := by
  change DifferentiableAt ℝ (fun X : Forty => X (if b then 2 else 1) - X 0) centres
  let p (i : Fin 40) : Forty →L[ℝ] Space3 := ContinuousLinearMap.proj i
  exact (p (if b then 2 else 1)).differentiableAt.fun_sub (p 0).differentiableAt

private theorem diffFirst :
    DifferentiableAt ℝ first centres := by
  have hd := diffEdge false
  exact (hd.norm ℝ (first_leg_ne_zero centres_good)).fun_inv
    (norm_ne_zero_iff.mpr (first_leg_ne_zero centres_good)) |>.fun_smul hd

private theorem diffSecond :
    DifferentiableAt ℝ second centres := by
  have he := diffEdge true
  have hf := diffFirst
  have hd : DifferentiableAt ℝ residual centres :=
    he.fun_sub ((hf.inner ℝ he).fun_smul hf)
  exact (hd.norm ℝ (residual_ne_zero centres_good)).fun_inv
    (norm_ne_zero_iff.mpr (residual_ne_zero centres_good)) |>.fun_smul hd

private theorem diffCoord {f : Forty → Space3} (hf : DifferentiableAt ℝ f centres) (i : Axis) :
    DifferentiableAt ℝ (fun X => f X i) centres :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Axis => ℝ) i).differentiableAt.comp centres hf

private theorem diffThird :
    DifferentiableAt ℝ third centres := by
  let f : Forty → Axis → ℝ := fun X => crossProduct (first X).ofLp (second X).ofLp
  change DifferentiableAt ℝ (fun X => WithLp.toLp 2 (f X)) centres
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm.differentiableAt.comp centres
  refine (differentiableAt_pi (Φ := f)).mpr fun i => ?_
  have hF := diffCoord diffFirst
  have hS := diffCoord diffSecond
  fin_cases i <;> simp only [f, cross_apply] <;>
    exact (hF _ |>.fun_mul (hS _)).fun_sub (hF _ |>.fun_mul (hS _))

theorem frame_differentiable : DifferentiableAt ℝ frame centres := by
  let f : Forty → Axis → Axis → ℝ := frame
  change DifferentiableAt ℝ f centres
  refine (differentiableAt_pi (Φ := f)).mpr fun i => ?_
  refine (differentiableAt_pi (Φ := fun X => f X i)).mpr fun j => ?_
  change DifferentiableAt ℝ (fun X => frameAxis X j i) centres
  fin_cases j
  · exact diffCoord diffFirst i
  · exact diffCoord diffSecond i
  · exact diffCoord diffThird i

end QG.Scalar.Laboratory.LabTriangle
