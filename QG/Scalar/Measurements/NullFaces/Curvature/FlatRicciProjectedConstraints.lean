import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciHarmonic
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadialProjection

/-! Projection of the intrinsic sphere equations in the vacuum rim rows. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (tangentBlock rawEven)
open QG.Scalar.Barriers (dot3_scale)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatFace_integrableSphere_of_continuousAt flatFaceSpherePartial_smoothOn
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private flatFaceSphereDiv_smoothOn from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciHarmonic
open private sphereGradient_component_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads

open private facePolar_sphereHessContDiffAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarExtension

set_option autoImplicit false
set_option maxHeartbeats 1300000

/-- Projecting the intrinsic mixed equation gives the scalar mixed
constraint. The angular block is the radial derivative of the metric
variation divided by the background radius squared. -/
theorem flatRicci_project_mixed {U : Set Space3} (hU : IsOpen U)
    (hSphere : sphere (0 : Space3) 1 ⊆ U) (H : Harmonics) (j : ModeIndex) (hj : 2 ≤ j.degree)
    {r : ℝ} {ℓ : Function3} {q : Vector3} {B : Space3 → Mat3}
    (hℓ : ContDiffOn ℝ 1 ℓ U) (hB : ∀ i k, ContDiffOn ℝ 1 (fun n => B n i k) U)
    (hTF : ∀ n : Angle, TTproject n.val (B n.val) = B n.val)
    (hrow : ∀ (n : Angle) (i : Axis),
      q i n.val + 2*r*flatFaceSpherePartial ℓ i n.val +
        r^2*flatFaceSphereTensorDiv B i n.val = 0) :
    (∫ n : Angle, ∑ i : Axis, q i n.val * sphereGradient (H.atMode j) n.val i ∂solid) =
      -(2*r*angular j*readScalar H j ℓ) +
        r^2*(∫ n : Angle, dot3 (B n.val) (sphereHess (H.atMode j) n.val) ∂solid) := by
  let G := sphereGradient (H.atMode j)
  let E (n : Space3) := ∑ i : Axis, flatFaceSpherePartial ℓ i n * G n i
  let F (n : Space3) := ∑ i : Axis, flatFaceSphereTensorDiv B i n * G n i
  have hG (n : Angle) (i : Axis) : ContinuousAt (fun x => G x i) n.val :=
    (sphereGradient_component_smooth (H.smooth j.degree j.component 4) i
      (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp n.property).trans_ne one_ne_zero))).continuousAt
  have hE : Integrable (fun n : Angle => E n.val) solid := integrable_finsetSum _ fun i _ =>
    flatFace_integrableSphere_of_continuousAt fun n =>
      (((flatFaceSpherePartial_smoothOn hU (m := 0) hℓ i).contDiffAt
        (hU.mem_nhds (hSphere n.property))).continuousAt).mul (hG n i)
  have hF : Integrable (fun n : Angle => F n.val) solid := integrable_finsetSum _ fun i _ =>
    flatFace_integrableSphere_of_continuousAt fun n =>
      (((flatFaceSphereDiv_smoothOn hU (k := 0) (fun k => hB k i)).contDiffAt
        (hU.mem_nhds (hSphere n.property))).continuousAt).mul (hG n i)
  have he (n : Angle) : (∑ i : Axis, q i n.val * G n.val i) =
      -(2*r)*E n.val-r^2*F n.val := by
    simp only [E,F,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by linear_combination G n.val i * hrow n i
  have hE' : (∫ n : Angle, E n.val ∂solid) = angular j * readScalar H j ℓ :=
    flatFaceSphereGradient_read hU hSphere H j hj hℓ
  have hF' : (∫ n : Angle, F n.val ∂solid) =
      -(∫ n : Angle, dot3 (B n.val) (sphereHess (H.atMode j) n.val) ∂solid) :=
    flatFaceSphereTensorDiv_gradient_adjoint hU hSphere H j hB hTF
  rw [integral_congr_ae (.of_forall he),integral_sub (hE.const_mul _) (hF.const_mul _),
    integral_const_mul,integral_const_mul,hE',hF']
  ring

/-- The trace projects to twice the radial derivative of the scalar metric
read. The shift term is the angular divergence of its radial flux. -/
theorem flatRicci_project_trace {U : Set Space3} (hU : IsOpen U)
    (hSphere : sphere (0 : Space3) 1 ⊆ U) (H : Harmonics) (j : ModeIndex) (hj : 2 ≤ j.degree)
    {ℓ v : Function3} {m : Vector3} {B : Space3 → Mat3}
    (hℓ : ContDiffOn ℝ 2 ℓ U) (hm : ∀ i, ContDiffOn ℝ 1 (m i) U)
    (hB : ∀ i k, ContDiffOn ℝ 2 (fun n => B n i k) U)
    (hTF : ∀ n : Angle, TTproject n.val (B n.val) = B n.val)
    (hrow : ∀ n : Angle, 2 * v n.val =
      2*ℓ n.val - flatFaceSphereDiv (fun i => flatFaceSpherePartial ℓ i) n.val +
        flatFaceSphereDiv (flatFaceSphereTensorDiv B) n.val + flatFaceSphereDiv m n.val) :
    2 * readScalar H j v =
      (2+angular j)*readScalar H j ℓ +
        (∫ n : Angle, dot3 (B n.val) (sphereHess (H.atMode j) n.val) ∂solid) -
        (∫ n : Angle, ∑ i : Axis, m i n.val * sphereGradient (H.atMode j) n.val i ∂solid) := by
  let Y := H.atMode j
  let A := flatFaceSphereDiv (fun i => flatFaceSpherePartial ℓ i)
  let C := flatFaceSphereDiv (flatFaceSphereTensorDiv B)
  let E := flatFaceSphereDiv m
  have hInt {f : Function3} (hf : ContDiffOn ℝ 0 f U) :
      Integrable (fun n : Angle => f n.val * Y n.val) solid :=
    flatFace_integrableSphere_of_continuousAt fun n =>
      ((hf.contDiffAt (hU.mem_nhds (hSphere n.property))).continuousAt).mul
        ((H.smooth j.degree j.component 0).continuous.continuousAt)
  have hA : ContDiffOn ℝ 0 A U :=
    flatFaceSphereDiv_smoothOn hU (k := 0) (fun i => flatFaceSpherePartial_smoothOn hU (m := 1) hℓ i)
  have hC : ContDiffOn ℝ 0 C U :=
    flatFaceSphereDiv_smoothOn hU (k := 0)
      (fun i => flatFaceSphereDiv_smoothOn hU (k := 1) (fun k => hB k i))
  have hE : ContDiffOn ℝ 0 E U := flatFaceSphereDiv_smoothOn hU (k := 0) hm
  have hE' : (∫ n : Angle, E n.val * Y n.val ∂solid) =
      -(∫ n : Angle, ∑ i : Axis, m i n.val * sphereGradient Y n.val i ∂solid) := by
    refine (flatFaceSphereDiv_adjoint hU hSphere hm (H.smooth j.degree j.component 1).contDiffOn).trans ?_
    refine congrArg Neg.neg (integral_congr_ae (.of_forall fun n => Finset.sum_congr rfl fun i _ => ?_))
    exact congrArg (m i n.val * ·) (flatFaceSpherePartial_eq_gradient Y i (mem_sphere_zero_iff_norm.mp n.property))
  have hℓI := (hInt (hℓ.of_le (by decide : (0 : ℕ∞ω) ≤ 2))).const_mul (2 : ℝ)
  have he (n : Angle) : 2*(v n.val*Y n.val) =
      2*(ℓ n.val*Y n.val) - A n.val*Y n.val + C n.val*Y n.val + E n.val*Y n.val := by
    linear_combination Y n.val * hrow n
  rw [show 2 * readScalar H j v = ∫ n : Angle, 2*(v n.val*Y n.val) ∂solid from
    (integral_const_mul 2 _).symm]
  rw [integral_congr_ae (.of_forall he)]
  erw [integral_add ((hℓI.sub (hInt hA)).add (hInt hC)) (hInt hE),
    integral_add (hℓI.sub (hInt hA)) (hInt hC), integral_sub hℓI (hInt hA)]
  rw [integral_const_mul,hE']
  change 2*readScalar H j ℓ-readScalar H j A+readScalar H j C +
    -(∫ n : Angle, ∑ i : Axis, m i n.val * sphereGradient Y n.val i ∂solid) = _
  rw [flatFaceSphereLaplacian_read hU hSphere H j hj hℓ,
    flatFaceSphereTensorDiv_trace_adjoint hU hSphere H j hB hTF]
  ring

/-- The angular tensor used by the projection is the literal physical
tangent block divided by the square of the positive cut radius. -/
def flatRicciNormalizedBlock {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} (D : QG.Canonical.Null.Diamond e b (0 : Label))
    (v : Metric4) (p : QuotientPoint × Space3) : Mat3 :=
  (p.1.2^2)⁻¹ • tangentBlock D v p.1 p.2

/-- The intrinsic tensor projection is exactly the raw even shape read
with the factor `a(a-2)` restored. -/
theorem flatRicci_normalizedBlock_read {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} (D : QG.Canonical.Null.Diamond e b (0 : Label))
    (v : Source) (H : Harmonics) (j : ModeIndex) (hj : 2 ≤ j.degree) {r : ℝ} (hr : r ≠ 0) :
    let a := angular j
    let A := polarA c a
    (∫ n : Angle, dot3 (flatRicciNormalizedBlock D v.1 ((0,r),n.val))
        (sphereHess (H.atMode j) n.val) ∂solid) =
      a*(a-2)*(rawEven D H v j r 0/(A*r)) := by
  intro a A
  have hj' : (2 : ℝ) ≤ j.degree := by exact_mod_cast hj
  have ha : 6 ≤ a := by
    dsimp [a,angular]
    nlinarith [mul_nonneg (sub_nonneg.mpr hj') (show 0 ≤ (j.degree : ℝ)+3 by positivity)]
  have hγ := QG.Geometry.gamma_pos c
  have hA : A ≠ 0 := (Real.sqrt_pos.2 (div_pos
    (mul_pos (by linarith : 0 < a) (by linarith : 0 < a-2)) hγ)).ne'
  have hScale (n : Angle) :
      dot3 (flatRicciNormalizedBlock D v.1 ((0,r),n.val)) (sphereHess (H.atMode j) n.val) =
        (r^2)⁻¹ * dot3 (tangentBlock D v.1 (0,r) n.val) (sphereHess (H.atMode j) n.val) := by
    change dot3 ((r^2)⁻¹ • _) _ = _
    simpa only [one_smul,mul_one] using dot3_scale ((r^2)⁻¹) 1
      (tangentBlock D v.1 (0,r) n.val) (sphereHess (H.atMode j) n.val)
  rw [integral_congr_ae (.of_forall hScale),integral_const_mul]
  change (r^2)⁻¹ * _ = a*(a-2)*(A*r*(_/(r^2*a*(a-2)))/(A*r))
  field_simp [hr,hA,show a ≠ 0 by linarith,show a-2 ≠ 0 by linarith]

/-- One radial derivative of the normalized angular metric projection
is the same angular read of its differentiated integrand at the cut. -/
theorem flatRicci_normalizedBlock_integral_hasDerivAt {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} (D : QG.Canonical.Null.Diamond e b (0 : Label))
    (v : Metric4) (H : Harmonics) (j : ModeIndex) {r : ℝ} (hr : r ≠ 0) (hp : (0,r) ∈ D.patch)
    (hv : ∀ n : Angle, ContDiffAt ℝ 1 v (radialMap D.q (0,r) n.val)) :
    let W (p : QuotientPoint × Space3) :=
      dot3 (flatRicciNormalizedBlock D v p) (sphereHess (H.atMode j) p.2)
    HasDerivAt (fun s => ∫ n : Angle, W ((0,s),n.val) ∂solid)
      (∫ n : Angle, flatRicciCutDerivative W ((0,r),n.val) ∂solid) r := by
  intro W
  refine flatRicciCut_integral_hasDerivAt (F := W) fun n => ?_
  let p : QuotientPoint × Space3 := ((0,r),n.val)
  have hn : n.val ≠ 0 :=
    norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp n.property).trans_ne one_ne_zero)
  have hq := ((D.chart.2.2.1 1).1.contDiffAt (D.chart.1.mem_nhds hp)).comp p contDiffAt_fst
  have hmap : ContDiffAt ℝ 1 (fun z : QuotientPoint × Space3 => radialMap D.q z.1 z.2) p :=
    hq.fst.prodMk (hq.snd.smul contDiffAt_snd)
  have hEntry (i k : Index) :
      ContDiffAt ℝ 1 (fun z : QuotientPoint × Space3 => v (radialMap D.q z.1 z.2) i k) p := by
    have he : ContDiffAt ℝ 1 (fun x : Four => v x i k) (radialMap D.q p.1 p.2) :=
      QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mp (hv n) i k
    exact he.comp p hmap
  have hFrame (i : Axis) :
      ContDiffAt ℝ 1 (fun z : QuotientPoint × Space3 => polarFrame D.q z.1 z.2 0 (axis i)) p := by
    have hS : ContDiffAt ℝ 1 (fun z : QuotientPoint × Space3 =>
        axis i - ⟪z.2,axis i⟫_ℝ • z.2) p :=
      contDiffAt_const.sub ((contDiffAt_snd.inner ℝ contDiffAt_const).smul contDiffAt_snd)
    simp only [polarFrame,map_zero,zero_add]
    let F (z : QuotientPoint × Space3) : Space3 :=
      (D.q z.1).2 • (axis i - ⟪z.2,axis i⟫_ℝ • z.2)
    have hF : ContDiffAt ℝ 1 F p := hq.snd.smul hS
    exact (contDiffAt_const (c := (0 : ℝ))).prodMk hF
  have hRadius : ContDiffAt ℝ 1 (fun z : QuotientPoint × Space3 => (z.1.2^2)⁻¹) p :=
    ((contDiffAt_snd.comp p contDiffAt_fst).pow 2).inv (pow_ne_zero 2 hr)
  change ContDiffAt ℝ 1 (fun z => dot3 (flatRicciNormalizedBlock D v z) (sphereHess (H.atMode j) z.2)) p
  unfold dot3
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ => ?_
  simp only [flatRicciNormalizedBlock,Matrix.smul_apply,smul_eq_mul,QG.Canonical.Null.tangentBlock,Matrix.of_apply]
  have hPair : ContDiffAt ℝ 1 (fun z : QuotientPoint × Space3 =>
      metricPair (v (radialMap D.q z.1 z.2)) (polarFrame D.q z.1 z.2 0 (axis i))
        (polarFrame D.q z.1 z.2 0 (axis k))) p := by
    refine ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ?_
    simpa only [Function.comp_def, QG.Scalar.Geometry.Gauge.coordinate_apply] using
      ((hEntry a b).mul ((QG.Scalar.Geometry.Gauge.coordinate a).contDiff.contDiffAt.comp p
        (hFrame i))).mul ((QG.Scalar.Geometry.Gauge.coordinate b).contDiff.contDiffAt.comp p
        (hFrame k))
  have hHess : ContDiffAt ℝ 1 (fun z : QuotientPoint × Space3 =>
      sphereHess (H.atMode j) z.2 i k) p :=
    (facePolar_sphereHessContDiffAt H j hn i k).comp p contDiffAt_snd
  exact (hRadius.mul hPair).mul hHess

end QG.Scalar.Laboratory
