import QG.Scalar.Measurements.Area.Traces.Momentum
import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie

/-! The linear launch cancels the tip metric in the normalized shape read.
This uses the actual Gram identity of the chosen observer at each amplitude. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Measurements.Area.Sky

open ScalarModel ScalarModel.Null Geometry.Gauge QG.Scalar.Laboratory Cone Barriers

open private hasDerivAt_metricPair freeVariationTensor screenAxis screenVariation
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private freeMetricEntry from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
open private tangent_axis_inner round_screen_det from QG.Scalar.Measurements.Area.VacuumArea
open private screenVariation_contract_of_supported from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleMatchedScreen
open private tensorHarmonic_screen_properties from QG.Scalar.Measurements.Area.Traces.TensorTrace
open private tensorHarmonic_screen from QG.Scalar.BlackHoles.Evaporation.Observations.EarModes
open private flatFaceSpherePartial_apply_screen from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie
open private coordinate_unit from QG.Scalar.Fields.Reconstruction.CausalNormal

set_option maxHeartbeats 950000

variable {g : ℝ → Metric4} {V : Set (ℝ × Four)} {c : Constants} {z : Amp}
  {tip : Four} {E : Frame} {r t : ℝ} {I : Band}

def vertex (I : Band) : Four := (2*I.center,0)

theorem line_eq (I : Band) (n : Space3) (t : ℝ) :
    line (vertex I) n t = (2*I.center-t,t • n) := by
  change (2*I.center+t*(-1),0+t • n) = _
  simp [sub_eq_add_neg]

private theorem angular_vacuum (h : MetricDomain g V) (e : Vertex g tip E r)
    (n X : Space3) (t : ℝ) :
    fderiv ℝ (fun m => rays g tip E 0 m t) n X = t • ((0,X) : Four) := by
  let L := ContinuousLinearMap.inr ℝ ℝ Space3
  let p := tip + t • ((-1,0) : Four)
  have he (m : Space3) : rays g tip E 0 m t = p + (t • L) m := by
    rw [rays_vacuum h e]
    change _ = tip + t • ((-1,0) : Four) + t • ((0,m) : Four)
    rw [add_assoc, ← smul_add]
    simp
  simp_rw [he]
  exact DFunLike.congr_fun (((t • L).hasFDerivAt (x := n)).const_add p).fderiv X

private theorem dot_variation (h : MetricDomain g V) (e : Vertex g (vertex I) E r)
    (hg : Tangent g c z) (n : Angle) (ht : 0 < t) {S : Mat3}
    (hS : dot3 (Project n.val) S = 0) :
    let U := rays g (vertex I) E
    dot3 (deriv (fun a => shape (g a) (U a) n.val t) 0) S =
      (t^2)⁻¹ * dot3 (screenVariation c I z U n.val t) S := by
  intro U
  let G (a : ℝ) := screenMetric (g a) (U a) t n.val
  have hc := (affine_angle h e ht.le).2 n.val
  have hX : DifferentiableAt ℝ (fun a => U a n.val t) 0 :=
    (hc.differentiableAt (by decide)).comp (0 : ℝ) (f := fun a => (a,n.val))
      (g := fun q : ℝ × Space3 => U q.1 q.2 t)
      (differentiableAt_id.prodMk (differentiableAt_const n.val))
  have hp : U 0 n.val t = (2*I.center-t,t • n.val) :=
    (rays_vacuum h e n.val t).trans (line_eq I n.val t)
  have hV (X : Space3) :
      fderiv ℝ (fun m => U 0 m t) n.val X = t • ((0,X) : Four) :=
    angular_vacuum h e _ X _
  have hn := mem_sphere_zero_iff_norm.mp n.property
  have hEntry (i j : Axis) :
      HasDerivAt (fun a => G a i j) (screenVariation c I z U n.val t i j) 0 := by
    have hd := hasDerivAt_metricPair (g := fun a => g a (U a n.val t))
      (fun i j => hg.moving h hX i j)
      (mixed hc (screenAxis n.val i)) (mixed hc (screenAxis n.val j))
    simp only [h.flat_pair, hp, angular_vacuum h e] at hd
    exact hd
  have hRound : G 0 = t^2 • Project n.val := by
    ext i j
    change metricPair (g 0 (U 0 n.val t))
      (fderiv ℝ (fun m => U 0 m t) n.val (screenAxis n.val i))
      (fderiv ℝ (fun m => U 0 m t) n.val (screenAxis n.val j)) = _
    rw [hV,hV,h.flat_pair]
    simp only [minkowski, Prod.smul_mk, smul_eq_mul, mul_zero, neg_zero, zero_add,
      real_inner_smul_left, real_inner_smul_right, Matrix.smul_apply, screenAxis,
      tangent_axis_inner n.val hn, pow_two]
    ring
  exact normalizedScreen_firstVariation ht hRound (round_screen_det hn ht) hS hEntry

private theorem gram_jet (h : MetricDomain g V) (e : Vertex g tip E r)
    (hg : Tangent g c z) (i j : Axis) :
    freeMetricEntry c z tip i j +
      (deriv E 0 (unit4 i.succ)).2 j + (deriv E 0 (unit4 j.succ)).2 i = 0 := by
  let X := unit4 i.succ
  let Y := unit4 j.succ
  have hpair : (fun a => metricPair (g a tip) (E a X) (E a Y)) =ᶠ[𝓝 0]
      fun _ => minkowski X Y := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr e.radius) e.radius] with a ha
    exact e.gram a ha X Y
  have hd (Z : Four) : HasDerivAt (fun a => E a Z) (deriv E 0 Z) 0 :=
    (ContinuousLinearMap.apply ℝ Four Z).hasFDerivAt.comp_hasDerivAt (0 : ℝ) e.derivative
  have hm := (hasDerivAt_metricPair (g := fun a => g a tip) (hg tip) (hd X) (hd Y)).unique
    ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hpair)
  have hf : metricPair (freeVariationTensor c z tip) X Y = freeMetricEntry c z tip i j := by
    simp [metricPair,X,Y,← coordinate_apply,coordinate_unit,mul_ite]
    rfl
  rw [e.id,ContinuousLinearMap.id_apply,ContinuousLinearMap.id_apply,hf,h.flat_pair,h.flat_pair] at hm
  simpa [X,Y,unit4,minkowski,axis,EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_left] using hm

private theorem gram_dot (h : MetricDomain g V) (e : Vertex g tip E r)
    (hg : Tangent g c z) (n : Angle) (j : ModeIndex) :
    let S := tensorHarmonic modes j n.val
    dot3 (Matrix.of (freeMetricEntry c z tip)) S +
      2 * ∑ i : Axis, ∑ b : Axis, S i b * (deriv E 0 (0,screenAxis n.val i)).2 b = 0 := by
  intro S
  have hn := mem_sphere_zero_iff_norm.mp n.property
  obtain ⟨hSym,_,hN⟩ := tensorHarmonic_screen modes j hn
  let B (i b : Axis) := (deriv E 0 (unit4 i.succ)).2 b
  have hsum (b : Axis) : (∑ i : Axis, S i b * n.val i) = 0 := by
    refine Eq.trans ?_ (congrFun hN b)
    exact Finset.sum_congr rfl fun i _ => congrArg (· * n.val i)
      (congrArg (fun M : Mat3 => M b i) hSym)
  have hP (i b : Axis) : (deriv E 0 (0,screenAxis n.val i)).2 b =
      B i b - n.val i * (deriv E 0 (0,n.val)).2 b := by
    rw [show ((0,screenAxis n.val i) : Four) = unit4 i.succ - n.val i • ((0,n.val) : Four) by
      simp [screenAxis,unit4],map_sub,map_smul]
    rfl
  have hA : (∑ i : Axis, ∑ b : Axis, S i b * (deriv E 0 (0,screenAxis n.val i)).2 b) =
      ∑ i : Axis, ∑ b : Axis, S i b * B i b := by
    rw [Finset.sum_comm,Finset.sum_comm (f := fun i b => S i b * B i b)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hP,mul_sub,Finset.sum_sub_distrib,← mul_assoc,← Finset.sum_mul]
    rw [hsum,zero_mul,sub_zero]
  have hB : (∑ i : Axis, ∑ b : Axis, S i b * B b i) =
      ∑ i : Axis, ∑ b : Axis, S i b * B i b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ =>
      congrArg (· * B i b) (congrArg (fun M : Mat3 => M i b) hSym)
  rw [hA,two_mul]
  nth_rw 1 [← hB]
  simp only [dot3,Matrix.of_apply,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun b _ => ?_
  have hj : freeMetricEntry c z tip i b + B i b + B b i = 0 := gram_jet h e hg i b
  linear_combination S i b * hj

def offsetEntry (g : ℝ → Metric4) (tip : Four) (E : Frame) (t : ℝ) (b : Axis)
    (n : Space3) := (offset g tip E n t).2 b

theorem offsetEntry_smooth (h : MetricDomain g V) (e : Vertex g tip E r)
    (ht : 0 ≤ t) (b : Axis) : ContDiff ℝ 1 (offsetEntry g tip E t b) :=
  (coordinate b.succ).contDiff.comp (offset_smooth h e ht)

private theorem partial_offset (h : MetricDomain g V) (e : Vertex g tip E r) (ht : 0 ≤ t)
    (n : Space3) (i b : Axis) :
    flatFaceSpherePartial (offsetEntry g tip E t b) i n =
      (fderiv ℝ (fun m => displacement (rays g tip E) m t) n (screenAxis n i)).2 b -
      t * (deriv E 0 (0,screenAxis n i)).2 b := by
  have hA := ((affine_angle h e ht).1.differentiable one_ne_zero n).hasFDerivAt
  have hi : HasFDerivAt (fun m : Space3 => ((-1,m) : Four))
      (ContinuousLinearMap.inr ℝ ℝ Space3) n :=
    (hasFDerivAt_const (-1 : ℝ) n).prodMk (hasFDerivAt_id n)
  have hB := hA.sub (((deriv E 0).hasFDerivAt.comp n hi).const_smul t)
  have hd := (coordinate b.succ).hasFDerivAt.comp n hB
  rw [flatFaceSpherePartial_apply_screen]
  exact DFunLike.congr_fun hd.fderiv _

def metricDot (c : Constants) (z : Amp) (p : Four) (S : Mat3) :=
  dot3 (Matrix.of (freeMetricEntry c z p)) S

theorem shape_screen (h : MetricDomain g V) (e : Vertex g (vertex I) E r)
    (hg : Tangent g c z) (n : Angle) (ht : 0 < t) (j : ModeIndex) :
    let U := rays g (vertex I) E
    let S := tensorHarmonic modes j n.val
    t * dot3 (deriv (fun a => shape (g a) (U a) n.val t) 0) S =
      t * (metricDot c z (line (vertex I) n.val t) S - metricDot c z (vertex I) S) +
        2 * ∑ b : Axis, ∑ i : Axis,
          S i b * flatFaceSpherePartial (offsetEntry g (vertex I) E t b) i n.val := by
  intro U S
  obtain ⟨hS,hPS,hSP,hTr⟩ := tensorHarmonic_screen_properties modes j
    (mem_sphere_zero_iff_norm.mp n.property)
  rw [dot_variation h e hg n ht hTr,
    screenVariation_contract_of_supported c I z U n t hS hPS hSP, line_eq,
    Finset.sum_comm (f := fun b i : Axis =>
      S i b * flatFaceSpherePartial (offsetEntry g (vertex I) E t b) i n.val)]
  have hg₀ := gram_dot h e hg n j
  have hm : metricDot c z (vertex I) S =
      -(2 * ∑ i : Axis, ∑ b : Axis, S i b * (deriv E 0 (0,screenAxis n.val i)).2 b) :=
    eq_neg_of_add_eq_zero_left hg₀
  rw [hm]
  simp_rw [partial_offset h e ht.le,mul_sub,
    mul_left_comm (S _ _) t,Finset.sum_sub_distrib,← Finset.mul_sum]
  unfold metricDot
  field_simp [ht.ne']
  ring_nf
  rfl

end QG.Scalar.Measurements.Area.Sky
