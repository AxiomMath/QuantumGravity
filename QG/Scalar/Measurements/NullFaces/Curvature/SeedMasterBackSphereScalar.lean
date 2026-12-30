import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphere
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedSphereHarmonic

/-! Scalar eigenvalue and gradient reads on the stereographic chart. -/

noncomputable section

open Matrix QG.ScalarModel
open QG.ScalarModel.Null (Harmonics ModeIndex angular sphereGradient)
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Laboratory

open private stereo stereo_smooth stereo_norm stereoTangent sphereFactor
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_sphereFactor_atPole from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciDoubleDivergence
open private seedSphere_div_gradient from QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedSphereHarmonic
open private flatFaceSpherePartial_mul from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereAdjoint
open private flatFaceSpherePartial_apply_screen from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie
open private flatFaceSpherePartial_coordinate from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereHarmonic

set_option autoImplicit false
set_option maxHeartbeats 1050000

private theorem seedMasterSphere_norm (O : Space3 ≃ₗᵢ[ℝ] Space3) (p : Four) :
    ‖O (stereo p)‖ = 1 := by
  rw [LinearIsometryEquiv.norm_map, stereo_norm]

private theorem seedMasterSphere_scalar_smooth (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) : ContDiff ℝ 3 (seedMasterSphereScalar H j O) :=
  (H.smooth j.degree j.component 3).comp
    (O.toLinearIsometry.toContinuousLinearMap.contDiff.comp stereo_smooth)

/-- The gradient paired with a chart tangent is the scalar chart derivative. -/
theorem seedMasterSphere_gradient (H : Harmonics) (j : ModeIndex) (O : Space3 ≃ₗᵢ[ℝ] Space3)
    (i : Index) (p : Four) :
    ⟪O (stereoTangent i p),sphereGradient (H.atMode j) (O (stereo p))⟫_ℝ =
      d4 (seedMasterSphereScalar H j O) i p := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial]
  simp_rw [← flatFaceSpherePartial_eq_gradient _ _ (seedMasterSphere_norm O p)]
  exact flatRicci_gradient_of_stereo p O ((H.smooth j.degree j.component 1).differentiable
    one_ne_zero _) i

private theorem seedMasterSphere_gradient_div {f : Function3} (hf : ContDiff ℝ 2 f)
    {n : Space3} (hn : ‖n‖ = 1) :
    flatFaceSphereDiv (flatFaceSpherePartial f) n = flatFaceSphereDiv (partialD f) n := by
  let S (x : Space3) : ℝ := ∑ i : Axis, x i * partialD f i x
  let X (i : Axis) (x : Space3) : ℝ := x i
  have hX (i : Axis) : DifferentiableAt ℝ (X i) n :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
  have hD (i : Axis) : DifferentiableAt ℝ (partialD f i) n :=
    (QG.Geometry.partialD_smooth (m := 1) hf i).differentiable one_ne_zero n
  have hS : DifferentiableAt ℝ S n := DifferentiableAt.fun_sum fun i _ => (hX i).mul (hD i)
  have hTerm (i : Axis) : flatFaceSpherePartial (flatFaceSpherePartial f i) i n =
      flatFaceSpherePartial (partialD f i) i n -
        (n i * flatFaceSpherePartial S i n + S n * (1 - n i * n i)) := by
    change flatFaceSpherePartial (fun x => partialD f i x - X i x * S x) i n = _
    have hd : fderiv ℝ (fun x => partialD f i x - X i x * S x) n =
        fderiv ℝ (partialD f i) n - fderiv ℝ (fun x => X i x * S x) n :=
      ((hD i).hasFDerivAt.sub ((hX i).mul hS).hasFDerivAt).fderiv
    rw [flatFaceSpherePartial_apply_screen, hd, _root_.sub_apply,
      ← flatFaceSpherePartial_apply_screen, ← flatFaceSpherePartial_apply_screen,
      flatFaceSpherePartial_mul (hX i) hS, flatFaceSpherePartial_coordinate]
    simp [X,kr]
  have hNorm : (∑ i : Axis, n i * n i) = 1 := by
    simp only [← pow_two, ← EuclideanSpace.real_norm_sq_eq, hn, one_pow]
  have hRad : (∑ i : Axis, (n i * flatFaceSpherePartial S i n + S n * (1 - n i * n i))) =
      2 * S n := by
    rw [Finset.sum_add_distrib, flatRicci_gradient_normal hn, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hNorm, zero_add]
    norm_num [mul_comm]
  simp only [flatFaceSphereDiv, flatRicci_gradient_normal (f := f) hn, mul_zero, sub_zero,
    hTerm, Finset.sum_sub_distrib, hRad, S]

/-- The coordinate Laplacian equals the eigenvalue times the conformal factor. -/
theorem seedMasterSphere_laplacian (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (p : Four) :
    let Y := seedMasterSphereScalar H j O
    d4 (d4 Y 2) 2 p + d4 (d4 Y 3) 3 p = -(sphereFactor p * angular j) * Y p := by
  have h := flatRicci_laplacian_of_stereo p O (f := H.atMode j)
    (fun _ => (H.smooth j.degree j.component 2).contDiffAt)
  change sphereFactor p * flatFaceSphereDiv (flatFaceSpherePartial (H.atMode j)) (O (stereo p)) =
    d4 (d4 (seedMasterSphereScalar H j O) 2) 2 p + d4 (d4 (seedMasterSphereScalar H j O) 3) 3 p at h
  rw [seedMasterSphere_gradient_div (f := H.atMode j) (H.smooth j.degree j.component 2)
    (seedMasterSphere_norm O p), seedSphere_div_gradient H j] at h
  dsimp only [seedMasterSphereScalar]
  linear_combination -h

theorem seedMasterSphere_laplacian_atPole (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (u r : ℝ) :
    let p := facePastArealPole u r
    let Y := seedMasterSphereScalar H j O
    d4 (d4 Y 2) 2 p + d4 (d4 Y 3) 3 p = -4 * angular j * Y p := by
  have h := seedMasterSphere_laplacian H j O (facePastArealPole u r)
  rw [(flatRicci_sphereFactor_atPole u r).1] at h
  simpa only [neg_mul] using h

end QG.Scalar.Laboratory
