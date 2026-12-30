import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciScreenDivergence

/-! Angular gradient and Laplacian in the conformal chart. -/

noncomputable section

open QG.ScalarModel
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Laboratory

open private stereo stereo_smooth stereoTangent stereoTangent_orth stereo_norm sphereFactor
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatFaceSpherePartial_apply_screen from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie
open private flatFaceAxisExpansion from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation
open private screenAxis from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation

set_option autoImplicit false
set_option maxHeartbeats 900000

private theorem flatRicci_screenSum (n w : Space3) :
    (∑ i : Axis, w i • screenAxis n i) = w - ⟪n,w⟫_ℝ • n := by
  let S := ContinuousLinearMap.id ℝ Space3 - (innerSL ℝ n).smulRight n
  have hS (i : Axis) : S (axis i) = screenAxis n i := by
    change axis i - ⟪n,axis i⟫_ℝ • n = _
    simp [screenAxis,axis,EuclideanSpace.inner_single_right]
  simp_rw [← hS,← map_smul,← map_sum,flatFaceAxisExpansion]
  rfl

/-- Coordinate components of the sphere gradient are first chart derivatives. -/
theorem flatRicci_gradient_of_stereo (p : Four) (O : Space3 ≃ₗᵢ[ℝ] Space3)
    {f : Function3} (hf : DifferentiableAt ℝ f (O (stereo p))) (j : Index) :
    let n := O (stereo p)
    let t := O (stereoTangent j p)
    (∑ i : Axis, t i * flatFaceSpherePartial f i n) =
      d4 (fun q => f (O (stereo q))) j p := by
  intro n t
  let L := O.toLinearIsometry.toContinuousLinearMap
  have ht : ⟪n,t⟫_ℝ = 0 := by
    rw [show ⟪n,t⟫_ℝ = _ from O.inner_map_map _ _,stereoTangent_orth]
  have hs : DifferentiableAt ℝ stereo p := stereo_smooth.differentiable (by norm_num) p
  have h := (hf.hasFDerivAt.comp p (L.hasFDerivAt.comp p hs.hasFDerivAt)).fderiv
  change fderiv ℝ (fun q => f (O (stereo q))) p = _ at h
  rw [d4,h]
  change _ = fderiv ℝ f n t
  simp_rw [flatFaceSpherePartial_apply_screen,← smul_eq_mul,← map_smul,← map_sum,
    flatRicci_screenSum,ht,zero_smul,sub_zero]

/-- Unit sphere gradient is tangential in the Cartesian representation. -/
theorem flatRicci_gradient_normal {f : Function3} {n : Space3} (hn : ‖n‖ = 1) :
    (∑ i : Axis, n i * flatFaceSpherePartial f i n) = 0 := by
  simp_rw [flatFaceSpherePartial_apply_screen,← smul_eq_mul,← map_smul,← map_sum,
    flatRicci_screenSum,real_inner_self_eq_norm_sq,hn,one_pow,one_smul,sub_self,map_zero]

/-- For the scalar Laplacian the conformal factor multiplies the two
pure angular coordinate derivatives. -/
theorem flatRicci_laplacian_of_stereo (p : Four) (O : Space3 ≃ₗᵢ[ℝ] Space3)
    {f : Function3} (hf : ∀ q : Four, ContDiffAt ℝ 2 f (O (stereo q))) :
    let F (q : Four) := f (O (stereo q))
    sphereFactor p * flatFaceSphereDiv (fun i => flatFaceSpherePartial f i) (O (stereo p)) =
      d4 (d4 F 2) 2 p + d4 (d4 F 3) 3 p := by
  intro F
  let N (q : Four) := O (stereo q)
  let V (y : Space3) : Space3 := WithLp.toLp 2 (fun i : Axis => flatFaceSpherePartial f i y)
  have hDiff : DifferentiableAt ℝ V (N p) := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm.differentiableAt.comp (N p)
    refine differentiableAt_pi.mpr fun i => ?_
    simp only [flatFaceSpherePartial_apply_screen]
    have hS : DifferentiableAt ℝ (fun n : Space3 => screenAxis n i) (N p) := by
      unfold screenAxis
      exact (differentiableAt_const _).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.smul differentiableAt_id)
    exact (((hf p).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply hS
  have hn (q : Four) : ‖N q‖ = 1 := by
    simpa only [N,LinearIsometryEquiv.norm_map] using stereo_norm q
  have hOrth : ⟪N p,V (N p)⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    simp only [star_trivial]
    simpa only [V,mul_comm] using flatRicci_gradient_normal (f := f) (hn p)
  have h := flatRicciSphereDiv_of_stereo p O hDiff hOrth
  let W (j : Index) (q : Four) := ⟪V (N q),O (stereoTangent j q)⟫_ℝ
  change _ = d4 (W 2) 2 p + d4 (W 3) 3 p at h
  have hW (j : Index) : W j = d4 F j := by
    funext q
    change ⟪V (N q),O (stereoTangent j q)⟫_ℝ = _
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    simp only [star_trivial]
    exact flatRicci_gradient_of_stereo q O ((hf q).differentiableAt two_ne_zero) j
  rw [hW,hW] at h
  exact h

end QG.Scalar.Laboratory
