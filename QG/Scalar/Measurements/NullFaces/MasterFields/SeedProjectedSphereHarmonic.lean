import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciProjectedConstraints

/-! Harmonic integration by parts for all degrees on the original sphere. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (tangentBlock rawEven)
open QG.Scalar.Barriers (dot3_scale)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatFace_integrableSphere_of_continuousAt flatFaceSpherePartial_smoothOn
  flatFaceSpherePartial_tangential from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private flatFaceSphereDiv_smoothOn from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciHarmonic
open private sphereGradient_component_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem seedSphere_low_linear (H : Harmonics) (j : ModeIndex) (hj : j.degree < 2) :
    ∃ (a : ℝ) (L : Space3 →L[ℝ] ℝ), ∀ y, H.atMode j y = a + L y := by
  let f := H.atMode j
  have hh := H.homogeneous j.degree j.component
  have hj' : j.degree = 0 ∨ j.degree = 1 := by omega
  rcases hj' with hj' | hj'
  · refine ⟨f 0,0,fun y => ?_⟩
    simpa only [f,Harmonics.atMode,hj',zero_smul,pow_zero,one_mul,
      _root_.zero_apply,add_zero] using (hh 0 y).symm
  · let L := fderiv ℝ f 0
    refine ⟨0,L,fun y => ?_⟩
    have hd : HasFDerivAt f L 0 :=
      ((H.smooth j.degree j.component 1).differentiable one_ne_zero).differentiableAt.hasFDerivAt
    have hLine : HasDerivAt (fun s : ℝ => s • y) y 0 :=
      by simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const y
    have h := hd.comp_hasDerivAt_of_eq 0 hLine (zero_smul ℝ y).symm
    have hEq : (fun s : ℝ => f (s • y)) = fun s => s * f y := by
      funext s
      simpa only [f,Harmonics.atMode,hj',pow_one] using hh s y
    change HasDerivAt (fun s : ℝ => f (s • y)) (L y) 0 at h
    rw [hEq] at h
    simpa only [zero_add,one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const (f y)).unique h

private theorem seedSphere_low_partials (H : Harmonics) (j : ModeIndex) (hj : j.degree < 2) :
    ∃ L : Space3 →L[ℝ] ℝ, ∀ i : Axis, partialD (H.atMode j) i = fun _ => L (axis i) := by
  obtain ⟨a,L,hL⟩ := seedSphere_low_linear H j hj
  refine ⟨L,fun i => funext fun y => ?_⟩
  have hd := L.hasFDerivAt (x := y)
  have h := hd.const_add a
  change HasFDerivAt (fun w => a + L w) L y at h
  rw [← funext hL] at h
  exact congrArg (fun M : Space3 →L[ℝ] ℝ => M (axis i)) h.fderiv

theorem seedSphere_low_hess (H : Harmonics) (j : ModeIndex) (hj : j.degree < 2) (n : Space3) :
    sphereHess (H.atMode j) n = 0 := by
  obtain ⟨L,hL⟩ := seedSphere_low_partials H j hj
  have hH : (Matrix.of fun i k => partialD (partialD (H.atMode j) i) k n) = 0 := by
    ext i k
    rw [Matrix.of_apply,hL]
    simp [partialD]
  rw [sphereHess,hH]
  simp [TTproject]

private theorem seedSphere_div_gradient (H : Harmonics) (m : ModeIndex) (n : Space3) :
    flatFaceSphereDiv (partialD (H.atMode m)) n = -angular m * H.atMode m n := by
  let f := H.atMode m
  by_cases hm : 2 ≤ m.degree
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hm
    have hd' : m.degree = d + 2 := by omega
    have ha : angular m = ((d : ℝ)+2)*(((d : ℝ)+2)+1) := by
      simp only [angular,hd',Nat.cast_add,Nat.cast_ofNat]
    have hh (s : ℝ) (y : Space3) : f (s • y) = s^(d+2) * f y := by
      simpa only [f,Harmonics.atMode,hd'] using H.homogeneous m.degree m.component s y
    rw [ha]
    exact flatFaceSphereDiv_harmonicGradient (H.smooth m.degree m.component 3) hh
      (H.harmonic m.degree m.component) n
  · obtain ⟨L,hL⟩ := seedSphere_low_partials H m (by omega)
    have hPart (i : Axis) : flatFaceSpherePartial (partialD f i) i n = 0 := by
      rw [show partialD f i = fun _ => L (axis i) from hL i]
      simp [flatFaceSpherePartial,partialD]
    have hEuler := congrFun (QG.Scalar.Barriers.euler_homogeneous
      ((H.smooth m.degree m.component 1).differentiable (by norm_num))
      (H.homogeneous m.degree m.component)) n
    change (∑ i : Axis, n i * partialD f i n) = (m.degree:ℝ) * f n at hEuler
    change flatFaceSphereDiv (partialD f) n = -angular m * f n
    simp only [flatFaceSphereDiv,hPart,Finset.sum_const_zero,zero_sub,hEuler]
    have hm' : m.degree = 0 ∨ m.degree = 1 := by omega
    rcases hm' with h | h
    · simp [angular,h]
    · norm_num [angular,h]


theorem seedSphere_zero_gradient (H : Harmonics) (j : ModeIndex) (hj : j.degree = 0) (n : Space3) :
    sphereGradient (H.atMode j) n = 0 := by
  have hY : H.atMode j = fun _ => H.atMode j 0 := by
    funext y
    simpa only [Harmonics.atMode,hj,zero_smul,pow_zero,one_mul] using
      (H.homogeneous j.degree j.component 0 y).symm
  rw [hY]
  ext i
  simp [sphereGradient,partialD]

/-- The scalar sphere projection of a divergence, in the canonical measure. -/
theorem seedSphere_div_read {U : Set Space3} (hU : IsOpen U)
    (hSphere : sphere (0 : Space3) 1 ⊆ U) (H : Harmonics) (j : ModeIndex)
    {m : Vector3} (hm : ∀ i, ContDiffOn ℝ 1 (m i) U) :
    readScalar H j (flatFaceSphereDiv m) =
      -(∫ n : Angle, ∑ i : Axis, m i n.val * sphereGradient (H.atMode j) n.val i ∂solid) := by
  refine (flatFaceSphereDiv_adjoint hU hSphere hm (H.smooth j.degree j.component 1).contDiffOn).trans ?_
  congr 1
  exact integral_congr_ae (.of_forall fun n => Finset.sum_congr rfl fun i _ =>
    congrArg (m i n.val * ·) (flatFaceSpherePartial_eq_gradient _ _ (mem_sphere_zero_iff_norm.mp n.property)))

/-- The scalar gradient read includes the constant and linear harmonics. -/
theorem seedSphere_gradient_read {U : Set Space3} (hU : IsOpen U)
    (hSphere : sphere (0 : Space3) 1 ⊆ U) (H : Harmonics) (j : ModeIndex)
    {f : Function3} (hf : ContDiffOn ℝ 1 f U) :
    (∫ n : Angle, ∑ i : Axis, flatFaceSpherePartial f i n.val *
      sphereGradient (H.atMode j) n.val i ∂solid) = angular j * readScalar H j f := by
  let Y := H.atMode j
  have hY : ContDiff ℝ 2 Y := H.smooth j.degree j.component 2
  have hDY (i : Axis) : ContDiffOn ℝ 1 (partialD Y i) U :=
    ((hY.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).contDiffOn
  have h := flatFaceSphereDiv_adjoint hU hSphere hDY hf
  have hLeft (n : Angle) : flatFaceSphereDiv (partialD Y) n.val * f n.val =
      -angular j * (f n.val * Y n.val) := by
    rw [seedSphere_div_gradient]; ring
  have hRight (n : Angle) : (∑ i : Axis, partialD Y i n.val * flatFaceSpherePartial f i n.val) =
      ∑ i : Axis, flatFaceSpherePartial f i n.val * sphereGradient Y n.val i := by
    have hn := mem_sphere_zero_iff_norm.mp n.property
    have hTerm (i : Axis) : flatFaceSpherePartial f i n.val * sphereGradient Y n.val i =
        partialD Y i n.val * flatFaceSpherePartial f i n.val -
          (∑ k : Axis, n.val k * partialD Y k n.val) * (n.val i * flatFaceSpherePartial f i n.val) := by
      rw [← flatFaceSpherePartial_eq_gradient Y i hn]
      change _ * (partialD Y i n.val - n.val i * ∑ k : Axis, n.val k * partialD Y k n.val) = _
      ring
    simp only [hTerm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      flatFaceSpherePartial_tangential f hn, mul_zero, sub_zero]
  rw [integral_congr_ae (.of_forall hLeft), integral_congr_ae (.of_forall hRight),
    integral_const_mul, neg_mul, neg_inj] at h
  exact h.symm

theorem seedSphere_laplacian_read {U : Set Space3} (hU : IsOpen U)
    (hSphere : sphere (0 : Space3) 1 ⊆ U) (H : Harmonics) (j : ModeIndex)
    {f : Function3} (hf : ContDiffOn ℝ 2 f U) :
    readScalar H j (flatFaceSphereDiv (flatFaceSpherePartial f)) =
      -(angular j * readScalar H j f) := by
  rw [seedSphere_div_read hU hSphere H j (fun i => flatFaceSpherePartial_smoothOn hU (m := 1) hf i),
    seedSphere_gradient_read hU hSphere H j (hf.of_le (by decide))]

end QG.Scalar.Laboratory
