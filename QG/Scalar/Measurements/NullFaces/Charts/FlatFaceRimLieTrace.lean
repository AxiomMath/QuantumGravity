import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie

/-! The scalar trace of the angular Lie block and its harmonic read. -/

noncomputable section

open Matrix MeasureTheory Metric Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Harmonics ModeIndex Seed lie polarFrame radialMap readScalar sphereGradient)
open QG.Canonical.Null (tangentBlock)
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Laboratory

open private vacuumTensor from QG.Scalar.Measurements.Area.VacuumArea
open private flatFaceRimLie_pair flatFaceSpherePartial_apply_screen
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie
open private flatFaceScreen_expansion from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation
open private screenAxis from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private flatFace_integrableSphere_of_continuousAt flatFaceSpherePartial_smoothOn
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem flatFaceRimScreenAxis_eq (n : Space3) (i : Axis) :
    screenAxis n i = flatFaceScreen n (axis i) := by
  simp [screenAxis,flatFaceScreen,axis,EuclideanSpace.inner_single_right]

private theorem flatFaceRimScreenAxis_sum (n : Space3) (hn : ‖n‖ = 1) :
    (∑ i : Axis, n i • screenAxis n i) = 0 := by
  simp_rw [flatFaceRimScreenAxis_eq]
  rw [flatFaceScreen_expansion, flatFaceScreen, real_inner_self_eq_norm_sq, hn]
  simp

private theorem flatFaceRimScreen_trace {J : Space3 → Four} {n : Space3}
    (hJ : DifferentiableAt ℝ J n) (hn : ‖n‖ = 1) :
    (∑ i : Axis, ⟪(fderiv ℝ J n (screenAxis n i)).2,screenAxis n i⟫_ℝ) =
      ∑ i : Axis, flatFaceSpherePartial (fun y => (J y).2 i) i n := by
  let W (i : Axis) := (fderiv ℝ J n (screenAxis n i)).2
  have hD (i : Axis) : W i i = flatFaceSpherePartial (fun y => (J y).2 i) i n := by
    rw [flatFaceSpherePartial_apply_screen]
    have h := (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp n hJ.hasFDerivAt.snd).fderiv)
    change fderiv ℝ (fun y => (J y).2 i) n = _ at h
    rw [h]
    rfl
  have hEntry (i : Axis) : ⟪W i, screenAxis n i⟫_ℝ = W i i - n i * ⟪W i,n⟫_ℝ := by
    rw [screenAxis, inner_sub_right, real_inner_smul_right]
    simp [axis,EuclideanSpace.inner_single_right]
  have hSum : (∑ i : Axis, n i * ⟪W i,n⟫_ℝ) = 0 := by
    let L := (innerSL ℝ n).comp ((ContinuousLinearMap.snd ℝ ℝ Space3).comp (fderiv ℝ J n))
    have hL (i : Axis) : L (screenAxis n i) = ⟪W i,n⟫_ℝ := real_inner_comm (W i) n
    simp_rw [← hL, ← smul_eq_mul, ← map_smul, ← map_sum, flatFaceRimScreenAxis_sum n hn, map_zero]
  change (∑ i : Axis, ⟪W i,screenAxis n i⟫_ℝ) = _
  simp only [hEntry, Finset.sum_sub_distrib, hSum, sub_zero, hD]

/-- The trace of the actual angular block, taken before harmonic projection,
is twice the radius times the sum of the projected Cartesian derivatives. -/
theorem SeedDiamondRawInputs.vacuum_rimLie_trace
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) (ξ : Four → Four) :
    let D := P.realize hχ hz
    ∀ (a : ℝ × ℝ), a ∈ D.patch → ∀ n : Angle,
      DifferentiableAt ℝ ξ (radialMap D.q a n.val) →
      (tangentBlock D (lie (fun _ => vacuumTensor) ξ) a n.val).trace =
        2 * a.2 * ∑ i : Axis, flatFaceSpherePartial
          (fun y => (ξ (radialMap D.q a y)).2 i) i n.val := by
  intro D a ha n hξ
  let p := radialMap D.q a n.val
  let J (y : Space3) := ξ (radialMap D.q a y)
  let W (i : Axis) := fderiv ℝ J n.val (screenAxis n.val i)
  have hq := congrArg (fun q : ℝ × ℝ => q.2) (P.vacuum_patch_ray_segment hχ hz a ha).1
  change (D.q a).2 = a.2 at hq
  have hMap : HasFDerivAt (fun y : Space3 => radialMap D.q a y)
      ((0 : Space3 →L[ℝ] ℝ).prod ((D.q a).2 • ContinuousLinearMap.id ℝ Space3)) n.val :=
    (hasFDerivAt_const (D.q a).1 n.val).prodMk ((hasFDerivAt_id n.val).const_smul (D.q a).2)
  have hJ : DifferentiableAt ℝ J n.val := hξ.comp n.val hMap.differentiableAt
  have hFrame (i : Axis) : polarFrame D.q a n.val 0 (axis i) = (0,a.2 • screenAxis n.val i) := by
    rw [P.vacuum_patch_frame hχ hz a ha]
    simp [screenAxis,axis,EuclideanSpace.inner_single_right]
  have hJet (i : Axis) : fderiv ℝ ξ p (0,a.2 • screenAxis n.val i) = W i := by
    have h := (hξ.hasFDerivAt.comp n.val hMap).fderiv
    change fderiv ℝ J n.val = (fderiv ℝ ξ p).comp
      ((0 : Space3 →L[ℝ] ℝ).prod ((D.q a).2 • ContinuousLinearMap.id ℝ Space3)) at h
    change (fderiv ℝ ξ p) (0,a.2 • screenAxis n.val i) = fderiv ℝ J n.val (screenAxis n.val i)
    rw [h]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, _root_.zero_apply,
      _root_.smul_apply, ContinuousLinearMap.id_apply, hq]
  have hEntry (i : Axis) : tangentBlock D (lie (fun _ => vacuumTensor) ξ) a n.val i i =
      (2 * a.2) * ⟪(W i).2,screenAxis n.val i⟫_ℝ := by
    have hξp : DifferentiableAt ℝ ξ p := hξ
    change metricPair (lie (fun _ => vacuumTensor) ξ p)
      (polarFrame D.q a n.val 0 (axis i)) (polarFrame D.q a n.val 0 (axis i)) = _
    rw [hFrame, flatFaceRimLie_pair hξp]
    simp only [hJet,minkowski,mul_zero,neg_zero,zero_mul,zero_add,real_inner_smul_left,
      real_inner_smul_right,real_inner_comm (screenAxis n.val i) (W i).2]
    ring
  simp only [Matrix.trace, Matrix.diag_apply, hEntry, ← Finset.mul_sum, W,
    flatFaceRimScreen_trace hJ (mem_sphere_zero_iff_norm.mp n.property)]
  rfl

/-- Vanishing of the angular Lie trace identifies the gradient read of
the spatial displacement with twice its normal scalar read. -/
theorem SeedDiamondRawInputs.vacuum_rimLie_trace_read
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0)
    (H : Harmonics) (m : ModeIndex) (ξ : Four → Four) :
    let D := P.realize hχ hz
    ∀ (a : ℝ × ℝ), a ∈ D.patch →
      (∀ n : Angle, ContDiffAt ℝ 1 ξ (radialMap D.q a n.val)) →
      (∀ n : Angle, (tangentBlock D (lie (fun _ => vacuumTensor) ξ) a n.val).trace = 0) →
      2 * readScalar H m (fun n => ∑ i : Axis, n i * (ξ (radialMap D.q a n)).2 i) =
        ∫ n : Angle, ∑ i : Axis, sphereGradient (H.atMode m) n.val i *
          (ξ (radialMap D.q a n.val)).2 i ∂solid := by
  intro D a ha hξ hT
  let v (i : Axis) (n : Space3) := (ξ (radialMap D.q a n)).2 i
  let U : Set Space3 := (fun n => radialMap D.q a n) ⁻¹' {p | ContDiffAt ℝ 1 ξ p}
  have hSmooth : IsOpen {p | ContDiffAt ℝ 1 ξ p} := isOpen_iff_mem_nhds.mpr fun _ hp =>
    (show ContDiffAt ℝ 1 ξ _ from hp).eventually (by simp)
  have hMap : ContDiff ℝ 1 (fun n => radialMap D.q a n) := by unfold radialMap; fun_prop
  have hU : IsOpen U := hSmooth.preimage hMap.continuous
  have hSphere : sphere (0 : Space3) 1 ⊆ U := fun n hn => hξ ⟨n,hn⟩
  have hv (i : Axis) : ContDiffOn ℝ 1 (v i) U := by
    intro n hn
    have hn' : ContDiffAt ℝ 1 ξ (radialMap D.q a n) := hn
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp n
      (hn'.comp n hMap.contDiffAt).snd).contDiffWithinAt
  have hr : 0 < a.2 := (D.chart.2.2.2 a ha).2.1
  rw [← one_mul (∫ n : Angle, ∑ i : Axis, sphereGradient (H.atMode m) n.val i * v i n.val ∂solid)]
  refine flatFaceSphereDiv_radius_read hU hSphere H m hv (r := 1) ?_
  intro n
  have he := P.vacuum_rimLie_trace hχ hz ξ a ha n ((hξ n).differentiableAt one_ne_zero)
  rw [hT n] at he
  have hs : (∑ i : Axis, flatFaceSpherePartial (v i) i n.val) = 0 :=
    (mul_eq_zero.mp he.symm).resolve_left (by positivity : 2 * a.2 ≠ 0)
  change 2 * (∑ i : Axis, n.val i * v i n.val) = -1 * flatFaceSphereDiv v n.val
  rw [flatFaceSphereDiv, hs]
  ring

end QG.Scalar.Laboratory
