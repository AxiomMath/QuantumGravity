import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereHarmonic
import QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarExtension

/-! Projection of the symmetric angular derivative against the literal raw tensor weight. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private project_transpose from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private coordinate_smooth from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private facePolar_sphereHessContDiffAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarExtension
open private sphereGradient_component_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem flatFaceSpherePartial_smoothOn {U : Set Space3} (hU : IsOpen U)
    {m : ℕ} {f : Function3} (hf : ContDiffOn ℝ (m+1 : ℕ) f U) (i : Axis) :
    ContDiffOn ℝ m (flatFaceSpherePartial f i) U := by
  have hD (j : Axis) : ContDiffOn ℝ m (partialD f j) U :=
    (hf.fderiv_of_isOpen hU (by norm_cast : (m : ℕ∞ω)+1 ≤ (↑(m+1) : ℕ∞ω))).clm_apply
      contDiffOn_const
  exact (hD i).sub ((coordinate_smooth i m).contDiffOn.mul
    (ContDiffOn.sum fun j _ => (coordinate_smooth j m).contDiffOn.mul (hD j)))

private theorem flatFace_integrableSphere_of_continuousAt {f : Function3}
    (hf : ∀ n : Angle, ContinuousAt f n.val) : Integrable (fun n : Angle => f n.val) solid := by
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  have h : Continuous (fun n : Angle => f n.val) := continuous_iff_continuousAt.mpr fun n =>
    (hf n).comp (f := Subtype.val) continuous_subtype_val.continuousAt
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The symmetric derivative of the angular displacement contributes
exactly `angular m - 2` times its unnormalized gradient projection. -/
theorem flatFaceSphereHess_symmGradient_adjoint {U : Set Space3} (hU : IsOpen U)
    (hSphere : sphere (0 : Space3) 1 ⊆ U)
    (H : Harmonics) (m : ModeIndex) (hm : 2 ≤ m.degree)
    {v : Vector3} (hv : ∀ i, ContDiffOn ℝ 1 (v i) U) :
    (∫ n : Angle, dot3 (Matrix.of fun i j =>
      flatFaceSpherePartial (v j) i n.val + flatFaceSpherePartial (v i) j n.val)
      (sphereHess (H.atMode m) n.val) ∂solid) =
      (angular m-2) * ∫ n : Angle, ∑ j : Axis, sphereGradient (H.atMode m) n.val j * v j n.val ∂solid := by
  let T := sphereHess (H.atMode m)
  let G := sphereGradient (H.atMode m)
  let f (i j : Axis) (n : Space3) := T n i j * flatFaceSpherePartial (v j) i n
  let g (j : Axis) (n : Space3) := G n j * v j n
  have hT (n : Angle) : (T n.val)ᵀ = T n.val :=
    ttproject_transpose _ (mem_sphere_zero_iff_norm.mp n.property) _
      (cartesianHessian_symm (H.smooth m.degree m.component 2) n.val)
  have hNe (n : Angle) : n.val ≠ (0 : Space3) :=
    norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp n.property).trans_ne one_ne_zero)
  have hI (i j : Axis) : Integrable (fun n : Angle => f i j n.val) solid :=
    flatFace_integrableSphere_of_continuousAt fun n =>
      (facePolar_sphereHessContDiffAt H m (hNe n) i j).continuousAt.mul
        (((flatFaceSpherePartial_smoothOn hU (m := 0) (hv j) i).contDiffAt
          (hU.mem_nhds (hSphere n.property))).continuousAt)
  have hJ (j : Axis) : Integrable (fun n : Angle => g j n.val) solid :=
    flatFace_integrableSphere_of_continuousAt fun n =>
      (sphereGradient_component_smooth (H.smooth m.degree m.component 4) j (hNe n)).continuousAt.mul
        ((hv j).contDiffAt (hU.mem_nhds (hSphere n.property))).continuousAt
  have hPoint (n : Angle) : dot3 (Matrix.of fun i j =>
      flatFaceSpherePartial (v j) i n.val + flatFaceSpherePartial (v i) j n.val) (T n.val) =
      2 * ∑ j : Axis, ∑ i : Axis, f i j n.val := by
    simp only [dot3,Matrix.of_apply,add_mul,Finset.sum_add_distrib]
    have hFirst : (∑ i : Axis, ∑ j : Axis, flatFaceSpherePartial (v j) i n.val * T n.val i j) =
        ∑ j : Axis, ∑ i : Axis, f i j n.val := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hSecond : (∑ j : Axis, ∑ i : Axis, flatFaceSpherePartial (v j) i n.val * T n.val j i) =
        ∑ j : Axis, ∑ i : Axis, f i j n.val := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have hs : T n.val j i = T n.val i j := congrArg (fun A : Mat3 => A i j) (hT n)
      rw [hs,mul_comm]
    rw [hFirst,hSecond,two_mul]
  have hCols (j : Axis) : (∫ n : Angle, ∑ i : Axis, f i j n.val ∂solid) =
      (angular m-2)/2 * ∫ n : Angle, g j n.val ∂solid :=
    flatFaceSphereHess_adjoint hU hSphere H m hm j (hv j)
  rw [integral_congr_ae (.of_forall hPoint),integral_const_mul,
    integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => hI i j)),
    integral_finsetSum _ (fun j _ => hJ j)]
  simp only [hCols,← Finset.mul_sum]
  ring


/-- Restoring the angular screen and adding a pure-trace radius term
leave the trace-free harmonic coefficient equal to the gradient read. -/
theorem flatFaceSphereHess_screen_symmGradient_adjoint {U : Set Space3} (hU : IsOpen U)
    (hSphere : sphere (0 : Space3) 1 ⊆ U)
    (H : Harmonics) (m : ModeIndex) (hm : 2 ≤ m.degree)
    {v : Vector3} (hv : ∀ i, ContDiffOn ℝ 1 (v i) U) (k : Function3) :
    (∫ n : Angle, dot3
      (Project n.val * (Matrix.of fun i j =>
        flatFaceSpherePartial (v j) i n.val + flatFaceSpherePartial (v i) j n.val) *
        Project n.val + k n.val • Project n.val)
      (sphereHess (H.atMode m) n.val) ∂solid) =
      (angular m - 2) * ∫ n : Angle,
        ∑ j : Axis, sphereGradient (H.atMode m) n.val j * v j n.val ∂solid := by
  refine (integral_congr_ae (.of_forall fun n => ?_)).trans
    (flatFaceSphereHess_symmGradient_adjoint hU hSphere H m hm hv)
  let P := Project n.val
  let A : Mat3 := Matrix.of fun i j =>
    flatFaceSpherePartial (v j) i n.val + flatFaceSpherePartial (v i) j n.val
  let B := Matrix.of fun i j => partialD (partialD (H.atMode m) i) j n.val
  let T := TTproject n.val B
  have hn := mem_sphere_zero_iff_norm.mp n.property
  have hP : Pᵀ = P := project_transpose _ hn
  have hPT : P * T = T := project_mul_ttproject _ hn _
  have hTP : T * P = T := ttproject_mul_project _ hn _
  have hTrace : T.trace = 0 := ttproject_trace _ hn _
  change dot3 (P * A * P + k n.val • P) T = dot3 A T
  simp only [dot3_eq_trace, transpose_add, transpose_mul, transpose_smul, hP, add_mul,
    smul_mul, trace_add, trace_smul, hPT, hTrace, smul_zero, add_zero]
  rw [Matrix.mul_assoc P (Aᵀ * P) T, Matrix.mul_assoc Aᵀ P T, hPT,
    trace_mul_comm P, Matrix.mul_assoc Aᵀ T P, hTP]

/-- The trace part of a Bondi angular block gives the radius correction
by the scalar adjoint on the same solid-angle measure. -/
theorem flatFaceSphereDiv_radius_read {U : Set Space3} (hU : IsOpen U)
    (hSphere : sphere (0 : Space3) 1 ⊆ U)
    (H : Harmonics) (m : ModeIndex) {v : Vector3}
    (hv : ∀ i, ContDiffOn ℝ 1 (v i) U) {r : ℝ} {β : Function3}
    (hβ : ∀ n : Angle, 2 * β n.val = -r * flatFaceSphereDiv v n.val) :
    2 * readScalar H m β = r * ∫ n : Angle,
      ∑ i : Axis, sphereGradient (H.atMode m) n.val i * v i n.val ∂solid := by
  have h := flatFaceSphereDiv_adjoint (f := H.atMode m) hU hSphere hv
    (H.smooth m.degree m.component 1).contDiffOn
  unfold readScalar
  rw [← integral_const_mul]
  calc
    _ = ∫ n : Angle, (-r) * (flatFaceSphereDiv v n.val * H.atMode m n.val) ∂solid := by
      apply integral_congr_ae
      exact .of_forall fun n => by
        change 2 * (β n.val * H.atMode m n.val) =
          -r * (flatFaceSphereDiv v n.val * H.atMode m n.val)
        rw [← mul_assoc, hβ, mul_assoc]
    _ = _ := by
      rw [integral_const_mul, h]
      rw [neg_mul_neg]
      apply congrArg (r * ·)
      apply integral_congr_ae
      exact .of_forall fun n => Finset.sum_congr rfl fun i _ => by
        rw [flatFaceSpherePartial_eq_gradient _ _ (mem_sphere_zero_iff_norm.mp n.property), mul_comm]

private theorem flatFaceSpherePartial_tangential (f : Function3) {n : Space3} (hn : ‖n‖ = 1) :
    (∑ i : Axis, n i * flatFaceSpherePartial f i n) = 0 := by
  have hNorm : (∑ i : Axis, n i ^ 2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hn, one_pow]
  simp_rw [flatFaceSpherePartial, mul_sub, Finset.sum_sub_distrib,
    ← mul_assoc, ← pow_two, ← Finset.sum_mul, hNorm, one_mul, sub_self]

/-- Projecting a scalar angular derivative onto the gradient of the
canonical harmonic multiplies the scalar read by the harmonic eigenvalue. -/
theorem flatFaceSphereGradient_read {U : Set Space3} (hU : IsOpen U)
    (hSphere : sphere (0 : Space3) 1 ⊆ U) (H : Harmonics) (m : ModeIndex)
    (hm : 2 ≤ m.degree) {g : Function3} (hg : ContDiffOn ℝ 1 g U) :
    (∫ n : Angle, ∑ i : Axis, flatFaceSpherePartial g i n.val *
      sphereGradient (H.atMode m) n.val i ∂solid) = angular m * readScalar H m g := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hm
  have hd' : m.degree = d + 2 := by omega
  let f := H.atMode m
  let l : ℝ := (d : ℝ) + 2
  have ha : angular m = l * (l + 1) := by simp only [angular, hd', l, Nat.cast_add, Nat.cast_ofNat]
  have hf : ContDiff ℝ 3 f := H.smooth m.degree m.component 3
  have hh (s : ℝ) (y : Space3) : f (s • y) = s ^ (d + 2) * f y := by
    have he := H.homogeneous m.degree m.component s y
    change f (s • y) = s ^ m.degree * f y at he
    rw [hd'] at he
    exact he
  have hz : grad2 f = 0 := H.harmonic m.degree m.component
  have hv (i : Axis) : ContDiffOn ℝ 1 (partialD f i) U :=
    (((hf.of_le (by decide : (2 : ℕ∞ω) ≤ 3)).fderiv_right (m := 1) (by decide)).clm_apply
      contDiff_const).contDiffOn
  have h := flatFaceSphereDiv_adjoint hU hSphere hv hg
  have hLeft (n : Angle) : flatFaceSphereDiv (partialD f) n.val * g n.val =
      -angular m * (g n.val * f n.val) := by
    rw [flatFaceSphereDiv_harmonicGradient hf hh hz n.val, ha]
    ring
  have hRight (n : Angle) : (∑ i : Axis, partialD f i n.val * flatFaceSpherePartial g i n.val) =
      ∑ i : Axis, flatFaceSpherePartial g i n.val * sphereGradient f n.val i := by
    have hn := mem_sphere_zero_iff_norm.mp n.property
    have hTerm (i : Axis) : flatFaceSpherePartial g i n.val * sphereGradient f n.val i =
        partialD f i n.val * flatFaceSpherePartial g i n.val -
          (∑ j : Axis, n.val j * partialD f j n.val) *
            (n.val i * flatFaceSpherePartial g i n.val) := by
      rw [← flatFaceSpherePartial_eq_gradient f i hn]
      change flatFaceSpherePartial g i n.val *
        (partialD f i n.val - n.val i * ∑ j : Axis, n.val j * partialD f j n.val) = _
      ring
    simp only [hTerm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      flatFaceSpherePartial_tangential g hn, mul_zero, sub_zero]
  rw [integral_congr_ae (.of_forall hLeft), integral_congr_ae (.of_forall hRight),
    integral_const_mul, neg_mul, neg_inj] at h
  exact h.symm

end QG.Scalar.Laboratory
