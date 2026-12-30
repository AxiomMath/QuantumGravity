import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimLieEntries

/-! Scalar and normal derivatives in the polar angular gradient read. -/

noncomputable section

open Matrix MeasureTheory Metric Set QG.ScalarModel
open QG.ScalarModel.Null (Harmonics ModeIndex angular readScalar sphereGradient)
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Laboratory

open private flatFaceSpherePartial_apply_screen from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie
open private screenAxis from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private flatFaceSpherePartial_tangential flatFace_integrableSphere_of_continuousAt
  flatFaceSpherePartial_smoothOn from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private flatFaceSpherePartial_mul from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereAdjoint
open private flatFaceSpherePartial_coordinate from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereHarmonic
open private sphereGradient_component_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads

set_option autoImplicit false
set_option maxHeartbeats 1000000

private def flatFaceRimNormal (J : Space3 → Four) (n : Space3) : ℝ :=
  ∑ i : Axis, n i * (J n).2 i

private theorem flatFaceRimGradient_screen (f : Function3) {n : Space3}
    (hn : ‖n‖ = 1) (w : Space3) :
    (∑ i : Axis, ⟪w,screenAxis n i⟫_ℝ * sphereGradient f n i) =
      ∑ i : Axis, w i * sphereGradient f n i := by
  have he (i : Axis) : ⟪w,screenAxis n i⟫_ℝ = w i - n i * ⟪w,n⟫_ℝ := by
    rw [screenAxis,inner_sub_right,real_inner_smul_right]
    simp [axis,EuclideanSpace.inner_single_right]
  have hz : (∑ i : Axis, n i * sphereGradient f n i) = 0 := by
    simp_rw [← flatFaceSpherePartial_eq_gradient f _ hn,flatFaceSpherePartial_tangential f hn]
  simp_rw [he,sub_mul,Finset.sum_sub_distrib,
    show ∀ i : Axis, n i * ⟪w,n⟫_ℝ * sphereGradient f n i =
      ⟪w,n⟫_ℝ * (n i * sphereGradient f n i) from fun i => by ring,
    ← Finset.mul_sum,hz,mul_zero,sub_zero]

private theorem flatFaceRimNormal_partial {J : Space3 → Four} {n : Space3}
    (hJ : DifferentiableAt ℝ J n) (i : Axis) :
    flatFaceSpherePartial (flatFaceRimNormal J) i n =
      ⟪(J n).2,screenAxis n i⟫_ℝ + ⟪n,(fderiv ℝ J n (screenAxis n i)).2⟫_ℝ := by
  let v (j : Axis) (y : Space3) := (J y).2 j
  have hv (j : Axis) : DifferentiableAt ℝ (v j) n :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp n hJ.snd
  have hx (j : Axis) : DifferentiableAt ℝ (fun y : Space3 => y j) n :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
  have hSum : flatFaceSpherePartial (flatFaceRimNormal J) i n =
      ∑ j : Axis, flatFaceSpherePartial (fun y => y j * v j y) i n := by
    simp only [flatFaceSpherePartial_apply_screen]
    let u (j : Axis) (y : Space3) := y j * v j y
    have hu (j : Axis) : DifferentiableAt ℝ (u j) n := (hx j).mul (hv j)
    change (fderiv ℝ (fun y => ∑ j : Axis, u j y) n) (screenAxis n i) =
      ∑ j : Axis, (fderiv ℝ (u j) n) (screenAxis n i)
    rw [fderiv_fun_sum (fun j _ => hu j),_root_.sum_apply]
  have h1 (j : Axis) : flatFaceSpherePartial (fun y : Space3 => y j) i n = screenAxis n i j := by
    rw [flatFaceSpherePartial_apply_screen]
    change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) j) n (screenAxis n i) = _
    rw [ContinuousLinearMap.fderiv]
    rfl
  have h2 (j : Axis) : flatFaceSpherePartial (v j) i n =
      (fderiv ℝ J n (screenAxis n i)).2 j := by
    rw [flatFaceSpherePartial_apply_screen]
    have he := (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp n hJ.hasFDerivAt.snd).fderiv)
    change fderiv ℝ (v j) n = _ at he
    rw [he]
    rfl
  rw [hSum]
  simp only [flatFaceSpherePartial_mul (hx _) (hv _), h1, h2, Finset.sum_add_distrib,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  rw [add_comm]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The scalar part of the angular mixed Lie entry supplies the fixed
harmonic eigenvalue times the time-component read. -/
theorem flatFaceRimLie_timeGradient_read {U : Set Space3} (hU : IsOpen U)
    (hSphere : sphere (0 : Space3) 1 ⊆ U) (H : Harmonics) (m : ModeIndex)
    (hm : 2 ≤ m.degree) {J : Space3 → Four} (hJ : ContDiffOn ℝ 1 J U) :
    (∫ n : Angle, ∑ i : Axis, (fderiv ℝ J n.val (screenAxis n.val i)).1 *
      sphereGradient (H.atMode m) n.val i ∂solid) =
      angular m * readScalar H m (fun y => (J y).1) := by
  refine (integral_congr_ae (.of_forall fun n => ?_)).trans
    (flatFaceSphereGradient_read hU hSphere H m hm hJ.fst)
  have hDiff := (hJ.contDiffAt (hU.mem_nhds (hSphere n.property))).differentiableAt one_ne_zero
  have h := hDiff.hasFDerivAt.fst.fderiv
  exact Finset.sum_congr rfl fun i _ => by
    rw [flatFaceSpherePartial_apply_screen,h]
    rfl

/-- The radial mixed Lie entry gives the scalar-gradient projection
of the time-plus-normal displacement, minus the spatial gradient read. -/
theorem flatFaceRimLie_radialGradient_read {U : Set Space3} (hU : IsOpen U)
    (hSphere : sphere (0 : Space3) 1 ⊆ U) (H : Harmonics) (m : ModeIndex)
    (hm : 2 ≤ m.degree) {J : Space3 → Four} (hJ : ContDiffOn ℝ 1 J U) :
    (∫ n : Angle, ∑ i : Axis, ((fderiv ℝ J n.val (screenAxis n.val i)).1 +
      ⟪n.val,(fderiv ℝ J n.val (screenAxis n.val i)).2⟫_ℝ) *
        sphereGradient (H.atMode m) n.val i ∂solid) =
      angular m * readScalar H m (fun y => (J y).1 + flatFaceRimNormal J y) -
        ∫ n : Angle, ∑ i : Axis, (J n.val).2 i * sphereGradient (H.atMode m) n.val i ∂solid := by
  let g (n : Space3) := (J n).1 + flatFaceRimNormal J n
  let G := sphereGradient (H.atMode m)
  have hNormal : ContDiffOn ℝ 1 (flatFaceRimNormal J) U := ContDiffOn.sum fun i _ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hJ.snd (mapsTo_univ _ _))
  have hg : ContDiffOn ℝ 1 g U := hJ.fst.add hNormal
  have hSphereSmooth (n : Angle) := hJ.contDiffAt (hU.mem_nhds (hSphere n.property))
  have hAt (n : Angle) (i : Axis) :
      flatFaceSpherePartial g i n.val =
        (fderiv ℝ J n.val (screenAxis n.val i)).1 +
          (⟪(J n.val).2,screenAxis n.val i⟫_ℝ +
            ⟪n.val,(fderiv ℝ J n.val (screenAxis n.val i)).2⟫_ℝ) := by
    have hJ' := (hSphereSmooth n).differentiableAt one_ne_zero
    have hG' := (hNormal.contDiffAt (hU.mem_nhds (hSphere n.property))).differentiableAt one_ne_zero
    rw [show flatFaceSpherePartial g i n.val =
        flatFaceSpherePartial (fun y => (J y).1) i n.val +
          flatFaceSpherePartial (flatFaceRimNormal J) i n.val by
      simp only [flatFaceSpherePartial_apply_screen,g,
        fderiv_fun_add hJ'.fst hG',_root_.add_apply]]
    rw [flatFaceRimNormal_partial hJ',flatFaceSpherePartial_apply_screen,hJ'.hasFDerivAt.fst.fderiv]
    rfl
  have hEq (n : Angle) :
      (∑ i : Axis, ((fderiv ℝ J n.val (screenAxis n.val i)).1 +
        ⟪n.val,(fderiv ℝ J n.val (screenAxis n.val i)).2⟫_ℝ) * G n.val i) =
        (∑ i : Axis, flatFaceSpherePartial g i n.val * G n.val i) -
          ∑ i : Axis, (J n.val).2 i * G n.val i := by
    rw [← flatFaceRimGradient_screen (H.atMode m) (mem_sphere_zero_iff_norm.mp n.property),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hAt]; ring
  have hGs (n : Angle) (i : Axis) : ContinuousAt (fun y => G y i) n.val :=
    (sphereGradient_component_smooth (H.smooth m.degree m.component 4) i
      (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp n.property).trans_ne one_ne_zero))).continuousAt
  have hI : Integrable (fun n : Angle => ∑ i : Axis, flatFaceSpherePartial g i n.val * G n.val i)
      solid := integrable_finsetSum _ fun i _ => flatFace_integrableSphere_of_continuousAt fun n =>
    ((flatFaceSpherePartial_smoothOn hU (m := 0) hg i).contDiffAt
      (hU.mem_nhds (hSphere n.property))).continuousAt.mul (hGs n i)
  have hK : Integrable (fun n : Angle => ∑ i : Axis, (J n.val).2 i * G n.val i) solid :=
    integrable_finsetSum _ fun i _ => flatFace_integrableSphere_of_continuousAt fun n =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp (hSphereSmooth n).continuousAt.snd).mul
        (hGs n i)
  rw [integral_congr_ae (.of_forall hEq), integral_sub hI hK,
    flatFaceSphereGradient_read hU hSphere H m hm hg]

end QG.Scalar.Laboratory
