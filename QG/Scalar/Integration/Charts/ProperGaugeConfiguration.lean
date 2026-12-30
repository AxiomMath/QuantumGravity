import QG.Scalar.Integration.Charts.ProperSliceRegularity
import QG.Scalar.Geometry.Spacetime.GaugeCalculus

/-! The configuration components of the actual marked gauge tangent. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Integration

open QG.ScalarModel QG.Canonical.ProperChange QG.Geometry.Hamiltonian
open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply linear_expansion)

variable {c : Constants} {Z : Development} {u : OpenPartialHomeomorph Four Four}
  {old new : Set Four} {p : Four} {G : ConstrainedFamily c Z u old new p}

/-- Point of the base moved slice at the time of the moved apparatus mark. -/
def ProperGauge.basePoint (u : OpenPartialHomeomorph Four Four) (p : Four) (r : Space3) : Four :=
  ((movedMark u p).1, r)

open ProperGauge

/-- Point of the actual marked slice in the varying moved chart. -/
def ProperGauge.movingPoint (G : ConstrainedFamily c Z u old new p) (q : ℝ × Space3) : Four :=
  ((movedMark (G.changes q.1) (G.marks q.1)).1, q.2)

/-- Actual marked slice expressed in the base moved chart. -/
def ProperGauge.relativeSlice (G : ConstrainedFamily c Z u old new p) (q : ℝ × Space3) : Four :=
  u.symm (G.changes q.1 (movingPoint G q))

/-- Parameter derivative of the actual relative marked slice. -/
def ProperGauge.gaugeVelocity (G : ConstrainedFamily c Z u old new p) (r : Space3) : Four :=
  deriv (fun a : ℝ => relativeSlice G (a, r)) 0

/-- The certified overlap at the origin expressed using the base data. -/
theorem ProperGauge.baseOverlap (G : ConstrainedFamily c Z u old new p) : Overlap c Z u old new p := by
  simpa only [G.base.1, G.base.2.1, G.base.2.2] using (G.overlap 0 G.zero_mem).2

/-- Every point of the qualifying base slice lies in the open overlap. -/
theorem ProperGauge.basePoint_mem (hG : GaugeVariation G) (r : Space3) : basePoint u p r ∈ new := by
  simpa only [basePoint, G.base.2.1, G.base.2.2] using hG.toSliceVariation.inside.self_of_nhds r

/-- The actual marked point specializes to its base chart at zero. -/
theorem ProperGauge.movingPoint_zero (G : ConstrainedFamily c Z u old new p) (r : Space3) :
    movingPoint G (0, r) = basePoint u p r := by
  simp only [movingPoint, basePoint, G.base.2.1, G.base.2.2]

/-- The relative marked slice is the base inclusion at zero. -/
theorem ProperGauge.relativeSlice_zero (hG : GaugeVariation G) (r : Space3) :
    relativeSlice G (0, r) = basePoint u p r := by
  change u.symm (G.changes 0 (movingPoint G (0, r))) = _
  rw [G.base.2.1, movingPoint_zero]
  exact u.left_inv ((baseOverlap G).newSubset (basePoint_mem hG r))

private theorem movingPoint_smooth (G : ConstrainedFamily c Z u old new p) (r : Space3) (n : ℕ) :
    ContDiffAt ℝ n (movingPoint G) (0, r) :=
  (((movedMark_smoothAt G.zero_mem n).fst).comp (0, r) contDiffAt_fst).prodMk contDiffAt_snd

private theorem originalSlice_smooth (hG : GaugeVariation G) (r : Space3) (n : ℕ) :
    ContDiffAt ℝ n (fun q : ℝ × Space3 => G.changes q.1 (movingPoint G q)) (0, r) := by
  have hq : ((0 : ℝ), movingPoint G (0, r)) ∈ G.domain ×ˢ new :=
    ⟨G.zero_mem, movingPoint_zero G r ▸ basePoint_mem hG r⟩
  have hOn := (G.changeSmooth n).contDiffAt
    ((G.domainOpen.prod (baseOverlap G).newOpen).mem_nhds hq)
  exact hOn.comp (0, r) (contDiffAt_fst.prodMk (movingPoint_smooth G r n))

/-- Joint parameter and spatial smoothness of the relative marked slice. -/
theorem ProperGauge.relativeSlice_smooth (hG : GaugeVariation G) (r : Space3) (n : ℕ) :
    ContDiffAt ℝ n (relativeSlice G) (0, r) := by
  have hT : G.changes 0 (movingPoint G (0, r)) ∈ u.target := by
    rw [G.base.2.1, movingPoint_zero]
    exact (baseOverlap G).oldSubset ((baseOverlap G).maps (basePoint_mem hG r))
  have hI := (G.overlap 0 G.zero_mem).1.smoothInverse n
  rw [G.base.2.1] at hI
  exact (hI.contDiffAt (u.open_target.mem_nhds hT)).comp (0, r) (originalSlice_smooth hG r n)

/-- The marked slice germ lands in the original side of the certified overlap. -/
theorem ProperGauge.originalSlice_mem (hG : GaugeVariation G) (r : Space3) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), r), G.changes q.1 (movingPoint G q) ∈ old := by
  apply (originalSlice_smooth hG r 1).continuousAt.eventually
  apply (baseOverlap G).oldOpen.mem_nhds
  change G.changes 0 (movingPoint G (0, r)) ∈ old
  rw [G.base.2.1, movingPoint_zero]
  exact (baseOverlap G).maps (basePoint_mem hG r)

/-- The parameter derivative exists at each marked base point. -/
theorem ProperGauge.gaugeVelocity_deriv (hG : GaugeVariation G) (r : Space3) :
    HasDerivAt (fun a : ℝ => relativeSlice G (a, r)) (gaugeVelocity G r) 0 := by
  have hi : HasDerivAt (fun a : ℝ => (a, r)) ((1, 0) : ℝ × Space3) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 r)
  exact ((relativeSlice_smooth hG r 1).differentiableAt_one.hasFDerivAt.comp_hasDerivAt 0
    hi).differentiableAt.hasDerivAt

private theorem gaugeVelocity_eq (hG : GaugeVariation G) (r : Space3) :
    gaugeVelocity G r =
      deriv (fun a : ℝ => u.symm (G.changes a ((movedMark (G.changes a) p).1, r))) 0 := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hG.fixed] with a ha
  simp only [relativeSlice, movingPoint, ha.2]

/-- The certified lapse is the time component of the actual relative velocity times the lapse. -/
theorem ProperGauge.smearing_lapse (hG : GaugeVariation G) (r : Space3) :
    G.smearing.u r = lapseOf ((pullback u Z).1 (basePoint u p r)) * (gaugeVelocity G r).1 := by
  simp only [ConstrainedFamily.smearing, basePoint, gaugeVelocity_eq hG r]

/-- The certified shift is the tangential part of the actual relative velocity. -/
theorem ProperGauge.smearing_shift (hG : GaugeVariation G) (i : Axis) (r : Space3) :
    G.smearing.Y i r =
      (gaugeVelocity G r).2 i + shiftOf ((pullback u Z).1 (basePoint u p r)) i *
        (gaugeVelocity G r).1 := by
  simp only [ConstrainedFamily.smearing, basePoint, gaugeVelocity_eq hG r]

theorem partialD_restrict {f : Function4} {t : ℝ} {r : Space3}
    (hf : DifferentiableAt ℝ f (t, r)) (i : Axis) :
    partialD (fun s => f (t, s)) i r = d4 f i.succ (t, r) := by
  let J := (0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)
  have hi : HasFDerivAt (fun s : Space3 => (t, s)) J r :=
    (hasFDerivAt_const t r).prodMk (hasFDerivAt_id r)
  exact DFunLike.congr_fun (hf.hasFDerivAt.comp r hi).fderiv (axis i)

theorem lapse_pos_of_signature {g : Tensor} (hh : (spatialBlock g).PosDef)
    (hg : g.det < 0) : 0 < lapseOf g := by
  have hi : g⁻¹ 0 0 = (spatialBlock g).det / g.det := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp [Fin.succAbove_zero, spatialBlock, div_eq_mul_inv, mul_comm]
  rw [lapseOf, hi]
  exact Real.sqrt_pos.mpr (neg_pos.mpr (inv_lt_zero.mpr (div_neg_of_pos_of_neg hh.det_pos hg)))

private theorem gauge_scalar_deriv (hG : GaugeVariation G) (r : Space3) :
    HasDerivAt (fun a => (G.movedSlice a).2.2.1 r)
      (fderiv ℝ (pullback u Z).2 (basePoint u p r) (gaugeVelocity G r)) 0 := by
  have ho := baseOverlap G
  have hd := ((ho.moved.scalar 1).contDiffAt (ho.newOpen.mem_nhds
    (basePoint_mem hG r))).differentiableAt_one
  apply (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (gaugeVelocity_deriv hG r)
    (relativeSlice_zero hG r).symm).congr_of_eventuallyEq
  have hc : Continuous (fun a : ℝ => (a, r)) := continuous_id.prodMk continuous_const
  filter_upwards [hc.continuousAt.eventually (originalSlice_mem hG r), hG.fixed] with a ha hfix
  change (G.developments a).2 (G.changes a (movingPoint G (a, r))) =
    Z.2 (u (u.symm (G.changes a (movingPoint G (a, r)))))
  rw [u.right_inv (ho.oldSubset ha), hfix.1]

/-- The actual scalar configuration tangent is the scalar slot of the
certified Hamiltonian generator with the marked relative smearing. -/
theorem gaugeScalarConfiguration_alignment (hG : GaugeVariation G) :
    G.movedTangent.2.2.1 = (sliceGenerator c (G.movedSlice 0) G.smearing).2.2.1 := by
  funext r
  let K := pullback u Z
  let q := basePoint u p r
  let X := gaugeVelocity G r
  have ho := baseOverlap G
  have hn := ho.moved.signature q (basePoint_mem hG r)
  have hd := ((ho.moved.scalar 1).contDiffAt
    (ho.newOpen.mem_nhds (basePoint_mem hG r))).differentiableAt_one
  have hN := (lapse_pos_of_signature hn.2.1 hn.2.2).ne'
  have hv := (Real.sqrt_pos.mpr hn.2.1.det_pos).ne'
  change deriv (fun a => (G.movedSlice a).2.2.1 r) 0 = _
  rw [(gauge_scalar_deriv hG r).deriv]
  change _ = G.smearing.u r *
    ((G.movedSlice 0).2.2.2 r /
      Real.sqrt ((sliceFields c (G.movedSlice 0)).metric c slicePotentials r).det) +
    ∑ i : Axis, G.smearing.Y i r * partialD (G.movedSlice 0).2.2.1 i r
  rw [sliceFields_metric, G.movedSlice_zero, smearing_lapse hG]
  simp_rw [smearing_shift hG]
  change fderiv ℝ K.2 q X =
    lapseOf (K.1 q) * X.1 * (scalarPi K q / Real.sqrt (spatialBlock (K.1 q)).det) +
      ∑ i : Axis, (X.2 i + shiftOf (K.1 q) i * X.1) *
        partialD (fun s => K.2 ((movedMark u p).1, s)) i r
  have hs (i : Axis) :
      partialD (fun s => K.2 ((movedMark u p).1, s)) i r = d4 K.2 i.succ q :=
    partialD_restrict hd i
  simp_rw [hs]
  rw [linear_expansion, Fin.sum_univ_succ]
  change X.1 * d4 K.2 0 q + (∑ i : Axis, X.2 i * d4 K.2 i.succ q) = _
  unfold scalarPi
  have hc : lapseOf (K.1 q) * X.1 *
      (Real.sqrt (spatialBlock (K.1 q)).det / lapseOf (K.1 q) *
        (d4 K.2 0 q - ∑ i, shiftOf (K.1 q) i * d4 K.2 i.succ q) /
        Real.sqrt (spatialBlock (K.1 q)).det) =
      X.1 * (d4 K.2 0 q - ∑ i, shiftOf (K.1 q) i * d4 K.2 i.succ q) := by
    field_simp [show lapseOf (K.1 q) ≠ 0 from hN,
      show Real.sqrt (spatialBlock (K.1 q)).det ≠ 0 from hv]
  rw [hc]
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_sub]
  rw [show (∑ i : Axis, X.1 * (shiftOf (K.1 q) i * d4 K.2 i.succ q)) =
      ∑ i : Axis, shiftOf (K.1 q) i * X.1 * d4 K.2 i.succ q from
    Finset.sum_congr rfl fun i _ => by ring]
  ring

/-- Spatial Jacobian column of the actual relative marked slice. -/
def ProperGauge.relativeSpatial (G : ConstrainedFamily c Z u old new p) (a : ℝ) (r : Space3)
    (i : Axis) : Four := fderiv ℝ (fun y => relativeSlice G (a, y)) r (axis i)

/-- At the origin the relative spatial columns are the coordinate vectors. -/
theorem ProperGauge.relativeSpatial_zero (hG : GaugeVariation G) (r : Space3) (i : Axis) :
    relativeSpatial G 0 r i = unit4 i.succ := by
  have he : (fun y => relativeSlice G (0, y)) = basePoint u p := funext (relativeSlice_zero hG)
  unfold relativeSpatial
  rw [he]
  have hi : HasFDerivAt (basePoint u p)
      ((0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)) r :=
    (hasFDerivAt_const _ r).prodMk (hasFDerivAt_id r)
  rw [hi.fderiv]
  rfl

private theorem fderiv_space_slot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × Space3 → E} {a : ℝ} {r : Space3} (h : DifferentiableAt ℝ F (a, r)) (v : Space3) :
    fderiv ℝ (fun y => F (a, y)) r v = fderiv ℝ F (a, r) (0, v) := by
  have hi : HasFDerivAt (fun y : Space3 => (a, y))
      ((0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)) r :=
    (hasFDerivAt_const _ r).prodMk (hasFDerivAt_id r)
  exact DFunLike.congr_fun (h.hasFDerivAt.comp r hi).fderiv v

private theorem gaugeVelocity_jointGerm (hG : GaugeVariation G) (r : Space3) :
    gaugeVelocity G =ᶠ[𝓝 r] fun y => fderiv ℝ (relativeSlice G) (0, y) (1, 0) := by
  refine .of_forall fun y => ?_
  have hi : HasDerivAt (fun a : ℝ => (a, y)) ((1, 0) : ℝ × Space3) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 y)
  exact ((relativeSlice_smooth hG y 1).differentiableAt_one.hasFDerivAt.comp_hasDerivAt 0 hi).deriv

/-- The actual relative velocity has a spatial derivative. -/
theorem ProperGauge.gaugeVelocity_differentiable (hG : GaugeVariation G) (r : Space3) :
    DifferentiableAt ℝ (gaugeVelocity G) r := by
  have hD := ((relativeSlice_smooth hG r 2).fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have he : DifferentiableAt ℝ (fun y : Space3 => fderiv ℝ (relativeSlice G) (0, y) (1, 0)) r :=
    (hD.comp r ((differentiableAt_const (c := (0 : ℝ))).prodMk differentiableAt_id)).clm_apply
      (differentiableAt_const _)
  exact he.congr_of_eventuallyEq (gaugeVelocity_jointGerm hG r)

/-- The parameter derivative of each relative spatial column is the spatial derivative of the velocity. -/
theorem ProperGauge.relativeSpatial_deriv (hG : GaugeVariation G) (r : Space3) (i : Axis) :
    HasDerivAt (fun a => relativeSpatial G a r i)
      (fderiv ℝ (gaugeVelocity G) r (axis i)) 0 := by
  let F := relativeSlice G
  have hS := relativeSlice_smooth hG r 2
  have hD := (hS.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hparam : HasDerivAt (fun a : ℝ => (a, r)) ((1, 0) : ℝ × Space3) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 r)
  have hspatial : HasFDerivAt (fun y : Space3 => (0, y))
      ((0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)) r :=
    (hasFDerivAt_const 0 r).prodMk (hasFDerivAt_id r)
  have hleft : HasDerivAt (fun a : ℝ => fderiv ℝ F (a, r) (0, axis i))
      (fderiv ℝ (fderiv ℝ F) (0, r) (1, 0) (0, axis i)) 0 := by
    exact (ContinuousLinearMap.apply ℝ Four ((0, axis i) : ℝ × Space3)).hasFDerivAt.comp_hasDerivAt 0 (hD.hasFDerivAt.comp_hasDerivAt 0 hparam)
  have hright : fderiv ℝ (gaugeVelocity G) r (axis i) =
      fderiv ℝ (fderiv ℝ F) (0, r) (0, axis i) (1, 0) := by
    rw [(gaugeVelocity_jointGerm hG r).fderiv_eq]
    have h := (ContinuousLinearMap.apply ℝ Four ((1, 0) : ℝ × Space3)).hasFDerivAt.comp r
      (hD.hasFDerivAt.comp r hspatial)
    exact DFunLike.congr_fun h.fderiv (axis i)
  rw [hright, (hS.isSymmSndFDerivAt (by simp)).eq (0, axis i) (1, 0)]
  apply hleft.congr_of_eventuallyEq
  have hc : Continuous (fun a : ℝ => (a, r)) := continuous_id.prodMk continuous_const
  filter_upwards [hc.continuousAt.eventually (hS.eventually (by simp))] with a ha
  exact fderiv_space_slot (ha.differentiableAt (by norm_num)) (axis i)

private theorem relativeMetric_germ (hG : GaugeVariation G) (r : Space3) (i j : Axis) :
    (fun a => (G.movedSlice a).1 r i j) =ᶠ[𝓝 0] fun a =>
      metricPair ((pullback u Z).1 (relativeSlice G (a, r)))
        (relativeSpatial G a r i) (relativeSpatial G a r j) := by
  let ho := baseOverlap G
  have hc : Continuous (fun a : ℝ => (a, r)) := continuous_id.prodMk continuous_const
  have hO := hc.continuousAt.eventually (eventually_eventually_nhds.mpr (originalSlice_mem hG r))
  have hR := hc.continuousAt.eventually ((relativeSlice_smooth hG r 1).eventually (by simp))
  filter_upwards [G.domainOpen.mem_nhds G.zero_mem, hG.toSliceVariation.inside,
    hG.fixed, hO, hR] with a ha hin hfix hOld hReg
  have hM : movingPoint G (a, r) ∈ new := hin r
  have hs : relativeSlice G (a, r) ∈ u.source := u.map_target (ho.oldSubset hOld.self_of_nhds)
  have hU₀ := (G.overlap 0 G.zero_mem).1.smooth 1
  rw [G.base.2.1] at hU₀
  have hU := (hU₀.contDiffAt (u.open_source.mem_nhds hs)).differentiableAt_one
  have hC := (((G.overlap a ha).1.smooth 1).contDiffAt
    ((G.changes a).open_source.mem_nhds ((G.overlap a ha).2.newSubset hM))).differentiableAt_one
  have hSpace : HasFDerivAt (fun y : Space3 => movingPoint G (a, y))
      ((0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)) r :=
    (hasFDerivAt_const (movingPoint G (a, r)).1 r).prodMk (hasFDerivAt_id r)
  have hSpace' : HasFDerivAt (fun y : Space3 => (a, y))
      ((0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)) r :=
    (hasFDerivAt_const _ r).prodMk (hasFDerivAt_id r)
  have hRel : DifferentiableAt ℝ (fun y => relativeSlice G (a, y)) r :=
    (hReg.differentiableAt_one.comp r hSpace'.differentiableAt)
  have he : (fun y => u (relativeSlice G (a, y))) =ᶠ[𝓝 r]
      fun y => G.changes a (movingPoint G (a, y)) := by
    have hcy : Continuous (fun y : Space3 => (a, y)) := continuous_const.prodMk continuous_id
    exact (hcy.continuousAt.eventually hOld).mono fun y hy => u.right_inv (ho.oldSubset hy)
  have hD (k : Axis) : fderiv ℝ u (relativeSlice G (a, r)) (relativeSpatial G a r k) =
      fderiv ℝ (G.changes a) (movingPoint G (a, r)) (unit4 k.succ) := by
    have hLeft := (hU.hasFDerivAt.comp r hRel.hasFDerivAt).fderiv
    have hRight := (hC.hasFDerivAt.comp r hSpace).fderiv
    exact DFunLike.congr_fun (hLeft.symm.trans (he.fderiv_eq.trans hRight)) (axis k)
  change metricPair ((G.developments a).1 (G.changes a (movingPoint G (a, r))))
    (fderiv ℝ (G.changes a) (movingPoint G (a, r)) (unit4 i.succ))
    (fderiv ℝ (G.changes a) (movingPoint G (a, r)) (unit4 j.succ)) = _
  rw [metricPair_pullback, hD, hD, he.eq_of_nhds, hfix.1]

theorem coordinate_unit4 (i j : Index) : coordinate i (unit4 j) = if i = j then 1 else 0 := by
  simpa only [coordinate_apply, QG.Scalar.Geometry.Gauge.matrixOf_apply,
    ContinuousLinearMap.id_apply, Matrix.one_apply] using
    congrArg (fun A : Tensor => A i j) QG.Scalar.Geometry.Gauge.matrixOf_id

private theorem gaugeMetric_deriv (hG : GaugeVariation G) (r : Space3) (i j : Axis) :
    let g := (pullback u Z).1
    let q := basePoint u p r
    let X := gaugeVelocity G
    HasDerivAt (fun a => (G.movedSlice a).1 r i j)
      (fderiv ℝ (fun z => g z i.succ j.succ) q (X r) +
        (∑ k, g q k j.succ * coordinate k (fderiv ℝ X r (axis i))) +
        ∑ k, g q i.succ k * coordinate k (fderiv ℝ X r (axis j))) 0 := by
  intro g q X
  have hg (k l : Index) : HasDerivAt (fun a : ℝ => g (relativeSlice G (a, r)) k l)
      (fderiv ℝ (fun z => g z k l) q (X r)) 0 := by
    have ho := baseOverlap G
    have hd := ((ho.moved.metric k l 1).contDiffAt
      (ho.newOpen.mem_nhds (basePoint_mem hG r))).differentiableAt_one
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (gaugeVelocity_deriv hG r)
      (relativeSlice_zero hG r).symm
  have hD (k : Index) (e : Axis) :
      HasDerivAt (fun a : ℝ => coordinate k (relativeSpatial G a r e))
        (coordinate k (fderiv ℝ X r (axis e))) 0 :=
    (coordinate k).hasFDerivAt.comp_hasDerivAt 0 (relativeSpatial_deriv hG r e)
  have hs := HasDerivAt.sum (u := Finset.univ) (fun k _ =>
    HasDerivAt.sum (u := Finset.univ) (fun l _ => ((hg k l).mul (hD k i)).mul (hD l j)))
  apply (hs.congr_of_eventuallyEq (relativeMetric_germ hG r i j)).congr_deriv
  simp only [relativeSlice_zero hG, relativeSpatial_zero hG, coordinate_unit4,
    Pi.mul_apply, add_mul, Finset.sum_add_distrib]
  have he₁ : (∑ k : Index, ∑ l : Index,
      fderiv ℝ (fun z => g z k l) q (X r) * (if k = i.succ then 1 else 0) *
        (if l = j.succ then 1 else 0)) =
      fderiv ℝ (fun z => g z i.succ j.succ) q (X r) := by
    simp [mul_ite]
  have he₂ : (∑ k : Index, ∑ l : Index,
      g q k l * coordinate k (fderiv ℝ X r (axis i)) * (if l = j.succ then 1 else 0)) =
      ∑ k : Index, g q k j.succ * coordinate k (fderiv ℝ X r (axis i)) := by
    simp [mul_ite]
  have he₃ : (∑ k : Index, ∑ l : Index,
      g q k l * (if k = i.succ then 1 else 0) * coordinate l (fderiv ℝ X r (axis j))) =
      ∑ l : Index, g q i.succ l * coordinate l (fderiv ℝ X r (axis j)) := by
    rw [Finset.sum_comm]
    simp [mul_ite, ite_mul]
  rw [he₁, he₂, he₃]

theorem speed_densitized (c : Constants) {g : Metric4} {q : Four}
    (hh : (spatialBlock (g q)).PosDef) :
    speed c.gamma (spatialBlock (g q)) (densitized c g q) = (2 : ℝ) • Kslice g q := by
  let h := spatialBlock (g q)
  let K := Kslice g q
  let T := dot3 h⁻¹ K
  let S := h⁻¹ * K * h⁻¹ - T • h⁻¹
  let v := Real.sqrt h.det
  have hInv := Matrix.mul_nonsing_inv h (isUnit_iff_ne_zero.mpr hh.det_pos.ne')
  have hInv' := Matrix.nonsing_inv_mul h (isUnit_iff_ne_zero.mpr hh.det_pos.ne')
  have hSym : h.IsSymm := Matrix.isHermitian_iff_isSymm.mp hh.1
  have hL : h * S = K * h⁻¹ - T • (1 : Mat3) := by
    simp only [S, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, hInv, Matrix.one_mul]
  have hB : h * S * h = K - T • h := by
    rw [hL, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc K, hInv',
      Matrix.mul_one]
  have hT : dot3 h S = -2 * T := by
    rw [QG.Geometry.dot3_trace, hSym.eq, hL, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_mul_comm K, Matrix.trace_one]
    have ht : (h⁻¹ * K).trace = T := by
      change _ = dot3 h⁻¹ K
      rw [QG.Geometry.dot3_trace, hSym.inv.eq]
    rw [ht]
    norm_num [Fintype.card_fin]
    ring
  have hvol : v ≠ 0 := (Real.sqrt_pos.mpr hh.det_pos).ne'
  have hγ := (QG.Geometry.gamma_pos c).ne'
  change (2 * c.gamma / v) • (h * ((v / c.gamma) • S) * h -
    (dot3 h ((v / c.gamma) • S) / 2) • h) = (2 : ℝ) • K
  rw [Matrix.mul_smul, Matrix.smul_mul, hB, QG.Geometry.dot3_comm h,
    QG.Geometry.dot3_scale, QG.Geometry.dot3_comm S h, hT]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  field_simp
  ring

private theorem det_smoothAt {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E} {g : E → Matrix ι ι ℝ}
    (hg : ∀ i j, ContDiffAt ℝ 1 (fun y => g y i j) q) :
    ContDiffAt ℝ 1 (fun y => (g y).det) q := by
  simp only [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  have hp (s : Finset ι) : ContDiffAt ℝ 1 (fun y => ∏ i ∈ s, g y (σ i) i) q := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.prod_empty] using (contDiffAt_const (c := (1 : ℝ)))
    | @insert i s hi h =>
      simpa only [Finset.prod_insert hi] using (hg (σ i) i).mul h
  exact hp _

theorem shiftOf_smoothAt {g : Metric4} {q : Four}
    (hg : ∀ i j, ContDiffAt ℝ 1 (fun y => g y i j) q)
    (hh : (spatialBlock (g q)).PosDef) (i : Axis) :
    ContDiffAt ℝ 1 (fun y => shiftOf (g y) i) q := by
  let h := fun y => spatialBlock (g y)
  have hH (i j : Axis) : ContDiffAt ℝ 1 (fun y => h y i j) q := hg i.succ j.succ
  have hI (i j : Axis) : ContDiffAt ℝ 1 (fun y => (h y)⁻¹ i j) q := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_apply]
    refine ((det_smoothAt hH).inv hh.det_pos.ne').mul (det_smoothAt ?_)
    intro k l
    by_cases hk : k = j
    · subst k
      simp only [Matrix.updateRow_self]
      exact contDiffAt_const
    · simpa only [Matrix.updateRow_ne hk] using hH k l
  exact ContDiffAt.sum fun j _ => (hI i j).mul (hg 0 j.succ)

theorem shiftOf_lower {g : Tensor} (hp : (spatialBlock g).PosDef) (j : Axis) :
    ∑ k, spatialBlock g j k * shiftOf g k = g 0 j.succ := by
  let h := spatialBlock g
  let b := fun k : Axis => g 0 k.succ
  have hm : h.mulVec (h⁻¹.mulVec b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),
      Matrix.one_mulVec]
  exact congrFun hm j

private theorem velocity_coordinate_partial (hG : GaugeVariation G) (r : Space3) (i : Axis)
    (k : Index) :
    partialD (fun y => coordinate k (gaugeVelocity G y)) i r =
      coordinate k (fderiv ℝ (gaugeVelocity G) r (axis i)) :=
  DFunLike.congr_fun ((coordinate k).hasFDerivAt.comp r
    (gaugeVelocity_differentiable hG r).hasFDerivAt).fderiv (axis i)

private theorem gaugeShift_partial (hG : GaugeVariation G) (r : Space3) (i k : Axis) :
    let g := (pullback u Z).1
    let q := basePoint u p r
    let X := gaugeVelocity G
    partialD (G.smearing.Y k) i r =
      coordinate k.succ (fderiv ℝ X r (axis i)) +
        shiftOf (g q) k * coordinate 0 (fderiv ℝ X r (axis i)) +
        (X r).1 * d4 (fun z => shiftOf (g z) k) i.succ q := by
  intro g q X
  let V := fun s : Four => shiftOf (g s) k
  let v := fun y : Space3 => V (basePoint u p y)
  let f := fun y : Space3 => coordinate 0 (X y)
  let w := fun y : Space3 => coordinate k.succ (X y)
  have ho := baseOverlap G
  have hq := ho.newOpen.mem_nhds (basePoint_mem hG r)
  have hg (a b : Index) : ContDiffAt ℝ 1 (fun z => g z a b) q := (ho.moved.metric a b 1).contDiffAt hq
  have hV : DifferentiableAt ℝ V q :=
    (shiftOf_smoothAt hg (ho.moved.signature q (basePoint_mem hG r)).2.1 k).differentiableAt_one
  have hv : DifferentiableAt ℝ v r :=
    hV.comp r ((differentiableAt_const (c := (movedMark u p).1)).prodMk differentiableAt_id)
  have hx := gaugeVelocity_differentiable hG r
  have hf : DifferentiableAt ℝ f r := (coordinate 0).differentiableAt.comp r hx
  have hw : DifferentiableAt ℝ w r := (coordinate k.succ).differentiableAt.comp r hx
  rw [show G.smearing.Y k = fun y => w y + v y * f y from funext (smearing_shift hG k)]
  have hadd : partialD (fun y => w y + v y * f y) i r =
      partialD w i r + partialD (fun y => v y * f y) i r := by
    unfold partialD
    exact DFunLike.congr_fun (fderiv_fun_add hw (hv.mul hf)) (axis i)
  rw [hadd, QG.Geometry.partialD_mul hv hf]
  rw [show partialD w i r = _ from velocity_coordinate_partial hG r i k.succ,
    show partialD f i r = _ from velocity_coordinate_partial hG r i 0,
    show partialD v i r = _ from partialD_restrict hV i]
  exact (add_assoc _ _ _).symm

/-- The actual spatial metric tangent is the metric slot of the certified
Hamiltonian generator. The marked-time velocity enters the lapse and shift. -/
theorem gaugeMetricConfiguration_alignment (hG : GaugeVariation G) :
    G.movedTangent.1 = (sliceGenerator c (G.movedSlice 0) G.smearing).1 := by
  funext r
  ext i j
  let g := (pullback u Z).1
  let q := basePoint u p r
  let X := gaugeVelocity G
  let f := fun y => g y i.succ j.succ
  have hq := basePoint_mem hG r
  have ho := baseOverlap G
  have hs := ho.moved.signature q hq
  have hN := (lapse_pos_of_signature hs.2.1 hs.2.2).ne'
  have hd : DifferentiableAt ℝ f q :=
    ((ho.moved.metric i.succ j.succ 1).contDiffAt (ho.newOpen.mem_nhds hq)).differentiableAt_one
  change deriv (fun a => (G.movedSlice a).1 r i j) 0 =
    (G.smearing.u r • speed c.gamma ((sliceFields c (G.movedSlice 0)).metric c slicePotentials r)
      ((sliceFields c (G.movedSlice 0)).momentum c slicePotentials r) +
      metricLie ((sliceFields c (G.movedSlice 0)).metric c slicePotentials) G.smearing.Y r) i j
  rw [(gaugeMetric_deriv hG r i j).deriv, sliceFields_metric, sliceFields_momentum, G.movedSlice_zero]
  have he :
      (sliceData c (pullback u Z) (movedMark u p).1).1 r = spatialBlock (g q) := rfl
  have hP :
      (sliceData c (pullback u Z) (movedMark u p).1).2.1 r = densitized c g q := rfl
  rw [he, hP, speed_densitized c hs.2.1, smearing_lapse hG]
  simp only [metricLie, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  have hSp (k : Axis) : QG.Geometry.entryD
      (sliceData c (pullback u Z) (movedMark u p).1).1 k i j r = d4 f k.succ q :=
    partialD_restrict hd k
  simp_rw [QG.Geometry.lieMetric, hSp, smearing_shift hG, gaugeShift_partial hG]
  have hK :
      2 * lapseOf (g q) * Kslice g q i j = d4 f 0 q -
        ∑ k : Axis, (shiftOf (g q) k * d4 f k.succ q +
          spatialBlock (g q) k j * d4 (fun y => shiftOf (g y) k) i.succ q +
          spatialBlock (g q) i k * d4 (fun y => shiftOf (g y) k) j.succ q) := by
    change 2 * lapseOf (g q) * (_ / (2 * lapseOf (g q))) = _
    rw [mul_comm, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hN)]
  have hNormal : lapseOf (g q) * (X r).1 * (2 * Kslice g q i j) =
      (X r).1 * (d4 f 0 q -
        ∑ k : Axis, (shiftOf (g q) k * d4 f k.succ q +
          spatialBlock (g q) k j * d4 (fun y => shiftOf (g y) k) i.succ q +
          spatialBlock (g q) i k * d4 (fun y => shiftOf (g y) k) j.succ q)) := by
    rw [← hK]
    ring
  have hβj : g q 0 j.succ = ∑ k, spatialBlock (g q) k j * shiftOf (g q) k := by
    rw [← shiftOf_lower (g := g q) hs.2.1 j]
    exact Finset.sum_congr rfl fun k _ => by
      rw [show spatialBlock (g q) j k = spatialBlock (g q) k j from
        (Matrix.isHermitian_iff_isSymm.mp hs.2.1.1).apply k j]
  have hβi : g q i.succ 0 = ∑ k, spatialBlock (g q) i k * shiftOf (g q) k := by
    rw [show g q i.succ 0 = g q 0 i.succ from hs.1.apply 0 i.succ]
    exact (shiftOf_lower hs.2.1 i).symm
  change fderiv ℝ f q (X r) + _ + _ = _
  rw [linear_expansion, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  change (X r).1 * d4 f 0 q + (∑ k : Axis, (X r).2 k * d4 f k.succ q) +
    (g q 0 j.succ * coordinate 0 (fderiv ℝ X r (axis i)) +
      ∑ k : Axis, spatialBlock (g q) k j * coordinate k.succ (fderiv ℝ X r (axis i))) +
    (g q i.succ 0 * coordinate 0 (fderiv ℝ X r (axis j)) +
      ∑ k : Axis, spatialBlock (g q) i k * coordinate k.succ (fderiv ℝ X r (axis j))) = _
  change _ = lapseOf (g q) * (X r).1 * (2 * Kslice g q i j) +
    ∑ k : Axis, (((X r).2 k + shiftOf (g q) k * (X r).1) * d4 f k.succ q +
      spatialBlock (g q) k j * (coordinate k.succ (fderiv ℝ X r (axis i)) +
        shiftOf (g q) k * coordinate 0 (fderiv ℝ X r (axis i)) +
        (X r).1 * d4 (fun y => shiftOf (g y) k) i.succ q) +
      spatialBlock (g q) i k * (coordinate k.succ (fderiv ℝ X r (axis j)) +
        shiftOf (g q) k * coordinate 0 (fderiv ℝ X r (axis j)) +
        (X r).1 * d4 (fun y => shiftOf (g y) k) j.succ q))
  rw [hβj, hβi, hNormal]
  simp only [add_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  simp only [mul_assoc, mul_left_comm, mul_comm]
  ring

/-- Once the two configuration slots are identified, full alignment is
equivalent to the two remaining momentum identities on the same slice. -/
theorem gaugeGeneratorAlignment_iff_momenta (hG : GaugeVariation G) :
    GaugeGeneratorAlignment G ↔
      G.movedTangent.2.1 = (sliceGenerator c (G.movedSlice 0) G.smearing).2.1 ∧
      G.movedTangent.2.2.2 = (sliceGenerator c (G.movedSlice 0) G.smearing).2.2.2 := by
  constructor
  · intro h
    exact ⟨congrArg (fun A : SliceData => A.2.1) h, congrArg (fun A : SliceData => A.2.2.2) h⟩
  · intro h
    exact Prod.ext (gaugeMetricConfiguration_alignment hG)
      (Prod.ext h.1 (Prod.ext (gaugeScalarConfiguration_alignment hG) h.2))

end QG.Scalar.Integration
