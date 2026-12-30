import QG.Scalar.Integration.Charts.ProperGaugeConfiguration
import QG.Scalar.Integration.Charts.Proper
import QG.Scalar.Geometry.Spacetime.HarmonicDevelopments

/-! A time-offset extension of the actual marked gauge slice. -/

noncomputable section

open Filter Matrix
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Integration
namespace ProperGauge

open QG.ScalarModel QG.Canonical.ProperChange QG.Scalar.Geometry.Gauge

variable {c : Constants} {Z : Development} {u : OpenPartialHomeomorph Four Four}
  {old new : Set Four} {p : Four} {G : ConstrainedFamily c Z u old new p}

private def offsetPoint (G : ConstrainedFamily c Z u old new p) (s : ℝ) (q : Four) : Four :=
  ((movedMark (G.changes q.1) (G.marks q.1)).1 + s*q.1, q.2)

private def relativeChart (G : ConstrainedFamily c Z u old new p) (q : ℝ × Four) : Four :=
  u.symm (G.changes q.1 q.2)

/-- Extend the relative marked slice in the base moved chart by adding
a time offset proportional to the family parameter. -/
def offsetChart (G : ConstrainedFamily c Z u old new p) (s : ℝ) (q : Four) : Four :=
  relativeChart G (q.1, offsetPoint G s q)

private theorem offsetPoint_smooth (s : ℝ) {q : Four} (hq : q.1 ∈ G.domain) (n : ℕ) :
    ContDiffAt ℝ n (offsetPoint G s) q := by
  have ht := ((movedMark_smoothAt hq n).fst).comp q contDiffAt_fst
  exact (ht.add (contDiffAt_const.mul contDiffAt_fst)).prodMk contDiffAt_snd

private theorem relativeChart_smooth {q : ℝ × Four} (ha : q.1 ∈ G.domain) (hq : q.2 ∈ new)
    (n : ℕ) : ContDiffAt ℝ n (relativeChart G) q := by
  have ho := (G.overlap q.1 ha).2
  have hC := (G.changeSmooth n).contDiffAt ((G.domainOpen.prod ho.newOpen).mem_nhds ⟨ha,hq⟩)
  have hI := (G.overlap 0 G.zero_mem).1.smoothInverse n
  rw [G.base.2.1] at hI
  exact (hI.contDiffAt (u.open_target.mem_nhds ((baseOverlap G).oldSubset (ho.maps hq)))).comp q hC

private theorem offsetPoint_zero (s : ℝ) (r : Space3) :
    offsetPoint G s (0,r) = basePoint u p r := by
  simp only [offsetPoint, basePoint, G.base.2.1, G.base.2.2, mul_zero, add_zero]

/-- Along the initial slice the extension is the base spatial inclusion. -/
theorem offsetChart_zero (hG : GaugeVariation G) (s : ℝ) (r : Space3) :
    offsetChart G s (0,r) = basePoint u p r := by
  rw [offsetChart, offsetPoint_zero, relativeChart, G.base.2.1]
  exact u.left_inv ((baseOverlap G).newSubset (basePoint_mem hG r))

/-- The offset chart is spatially and parametrically smooth at the base slice. -/
theorem offsetChart_smooth (hG : GaugeVariation G) (s : ℝ) (r : Space3) (n : ℕ) :
    ContDiffAt ℝ n (offsetChart G s) (0,r) := by
  have hq : offsetPoint G s (0,r) ∈ new := offsetPoint_zero s r ▸ basePoint_mem hG r
  exact (relativeChart_smooth G.zero_mem hq n).comp (0,r)
    (contDiffAt_fst.prodMk (offsetPoint_smooth s G.zero_mem n))

private theorem relativeChart_space_derivative {x : Four} (hx : x ∈ new) (v : Four) :
    fderiv ℝ (relativeChart G) (0,x) (0,v) = v := by
  have h : (fun y => relativeChart G (0,y)) =ᶠ[𝓝 x] id := by
    filter_upwards [(baseOverlap G).newOpen.mem_nhds hx] with y hy
    change u.symm (G.changes 0 y) = y
    rw [G.base.2.1, u.left_inv ((baseOverlap G).newSubset hy)]
  have hi : HasFDerivAt (fun y : Four => ((0 : ℝ),y))
      ((0 : Four →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Four)) x :=
    (hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x)
  have he := ((relativeChart_smooth G.zero_mem hx 1).differentiableAt_one.hasFDerivAt.comp x hi).fderiv
  change fderiv ℝ (fun y => relativeChart G (0,y)) x = _ at he
  rw [h.fderiv_eq, fderiv_id] at he
  exact (DFunLike.congr_fun he v).symm

/-- The time derivative gains precisely the added time offset. -/
theorem offsetChart_time_deriv (hG : GaugeVariation G) (s : ℝ) (r : Space3) :
    HasDerivAt (fun a : ℝ => offsetChart G s (a,r)) (gaugeVelocity G r + (s,0)) 0 := by
  let t : ℝ → ℝ := fun a => (movedMark (G.changes a) (G.marks a)).1
  let x := basePoint u p r
  let J := fderiv ℝ (relativeChart G) (0,x)
  have ht : HasDerivAt t (deriv t 0) 0 := ((movedMark_smoothAt G.zero_mem 1).fst).differentiableAt_one.hasDerivAt
  have h0 : t 0 = x.1 := by simp only [t, x, basePoint, G.base.2.1, G.base.2.2]
  have hBase : HasDerivAt (fun a : ℝ => (a,(t a,r))) (1,(deriv t 0,0)) 0 :=
    (hasDerivAt_id 0).prodMk (ht.prodMk (hasDerivAt_const 0 r))
  have hOffset : HasDerivAt (fun a : ℝ => (a,(t a + s*a,r))) (1,(deriv t 0 + s,0)) 0 := by
    have hs : HasDerivAt (fun a : ℝ => s*a) s 0 := by
      simpa only [mul_one, id_eq] using (hasDerivAt_id 0).const_mul s
    exact (hasDerivAt_id 0).prodMk ((ht.add hs).prodMk (hasDerivAt_const 0 r))
  have hJ : HasFDerivAt (relativeChart G) J (0,x) :=
    (relativeChart_smooth G.zero_mem (basePoint_mem hG r) 1).differentiableAt_one.hasFDerivAt
  have hBase' : HasDerivAt (fun a => relativeSlice G (a,r)) (J (1,(deriv t 0,0))) 0 :=
    hJ.comp_hasDerivAt_of_eq 0 hBase (by rw [h0]; rfl)
  have hOffset' : HasDerivAt (fun a => offsetChart G s (a,r)) (J (1,(deriv t 0 + s,0))) 0 :=
    hJ.comp_hasDerivAt_of_eq 0 hOffset (by change (0,x) = (0,offsetPoint G s (0,r)); rw [offsetPoint_zero])
  rw [show (1,(deriv t 0 + s,0)) = (1,(deriv t 0,0)) + ((0,(s,0)) : ℝ × Four) by simp,
    map_add, relativeChart_space_derivative (basePoint_mem hG r)] at hOffset'
  rw [gaugeVelocity, hBase'.deriv]
  exact hOffset'

/-- The spatial differential is the inclusion of the base slice. -/
theorem offsetChart_fderiv_spatial (hG : GaugeVariation G) (s : ℝ) (r v : Space3) :
    fderiv ℝ (offsetChart G s) (0,r) (0,v) = (0,v) := by
  have he : (fun y => offsetChart G s (0,y)) = basePoint u p := funext (offsetChart_zero hG s)
  have hi : HasFDerivAt (fun y : Space3 => ((0 : ℝ),y))
      ((0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)) r :=
    (hasFDerivAt_const _ r).prodMk (hasFDerivAt_id r)
  have hb : HasFDerivAt (basePoint u p)
      ((0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)) r :=
    (hasFDerivAt_const _ r).prodMk (hasFDerivAt_id r)
  have hL := ((offsetChart_smooth hG s r 1).differentiableAt_one.hasFDerivAt.comp r hi).fderiv
  change fderiv ℝ (fun y => offsetChart G s (0,y)) r = _ at hL
  rw [he, hb.fderiv] at hL
  exact (DFunLike.congr_fun hL v).symm

/-- The time column of the full differential includes the time offset. -/
theorem offsetChart_fderiv_time (hG : GaugeVariation G) (s : ℝ) (r : Space3) :
    fderiv ℝ (offsetChart G s) (0,r) (1,0) = gaugeVelocity G r + (s,0) := by
  have hi : HasDerivAt (fun a : ℝ => (a,r)) ((1,0) : Four) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 r)
  have hC := (offsetChart_smooth hG s r 1).differentiableAt_one.hasFDerivAt
  have he := (hC.comp_hasDerivAt 0 hi).deriv
  change deriv (fun a => offsetChart G s (a,r)) 0 = _ at he
  exact he.symm.trans (offsetChart_time_deriv hG s r).deriv

/-- The determinant is the time component of the offset velocity. -/
theorem offsetChart_jacobian_det (hG : GaugeVariation G) (s : ℝ) (r : Space3) :
    (jacobian (offsetChart G s) (0,r)).det = s + (gaugeVelocity G r).1 := by
  let A := jacobian (offsetChart G s) (0,r)
  have hs (j : Axis) (i : Index) : A i j.succ = (1 : Tensor) i j.succ := by
    change matrixOf (fderiv ℝ (offsetChart G s) (0,r)) i j.succ = _
    rw [matrixOf_apply, show unit4 j.succ = (0,axis j) from rfl, offsetChart_fderiv_spatial hG]
    rw [← matrixOf_id, matrixOf_apply]
    rfl
  have hblock : A.submatrix Fin.succ (0 : Index).succAbove = (1 : Mat3) := by
    ext i j
    rw [Matrix.submatrix_apply, Fin.succAbove_zero, hs]
    simp [Matrix.one_apply]
  rw [show (jacobian (offsetChart G s) (0,r)).det = A.det from rfl, Matrix.det_succ_row_zero,
    Fin.sum_univ_succ]
  have htop (j : Axis) : A 0 j.succ = 0 := by rw [hs]; simp [Fin.succ_ne_zero j |>.symm]
  simp only [htop, mul_zero, zero_mul, Finset.sum_const_zero, Fin.val_zero, pow_zero, one_mul,
    hblock, Matrix.det_one, mul_one, add_zero]
  change at4 (fderiv ℝ (offsetChart G s) (0,r) (1,0)) 0 = _
  rw [offsetChart_fderiv_time hG]
  exact add_comm _ _

/-- Pull back the base moved development by the offset chart. -/
def offsetDevelopment (G : ConstrainedFamily c Z u old new p) (s : ℝ) : Development :=
  (pullMetric (offsetChart G s) (pullback u Z).1, (pullback u Z).2 ∘ offsetChart G s)

private theorem metricPair_unit (g : Tensor) (i j : Index) :
    metricPair g (unit4 i) (unit4 j) = g i j := by
  have hu (a b : Index) : coordinate a (unit4 b) = if a = b then 1 else 0 := by
    simpa only [matrixOf_apply, ContinuousLinearMap.id_apply, Matrix.one_apply, coordinate_apply]
      using congrFun (congrFun matrixOf_id a) b
  simp [metricPair, ← coordinate_apply, hu, mul_ite]

/-- The offset leaves the initial induced spatial metric at the marked point unchanged. -/
theorem offsetDevelopment_spatialBlock_zero (hG : GaugeVariation G) (s : ℝ) (r : Space3) :
    spatialBlock ((offsetDevelopment G s).1 (0,r)) =
      spatialBlock ((pullback u Z).1 (basePoint u p r)) := by
  ext i j
  change pullMetric (offsetChart G s) (pullback u Z).1 (0,r) i.succ j.succ = _
  rw [pullMetric_eq, Matrix.of_apply, offsetChart_zero hG,
    show unit4 i.succ = (0,axis i) from rfl, show unit4 j.succ = (0,axis j) from rfl]
  rw [offsetChart_fderiv_spatial hG, offsetChart_fderiv_spatial hG]
  exact metricPair_unit _ i.succ j.succ

private theorem offsetChart_smooth_of_mem (s : ℝ) {q : Four}
    (ha : q.1 ∈ G.domain) (hq : offsetPoint G s q ∈ new) (n : ℕ) :
    ContDiffAt ℝ n (offsetChart G s) q :=
  (relativeChart_smooth ha hq n).comp q (contDiffAt_fst.prodMk (offsetPoint_smooth s ha n))

private theorem offsetChart_smooth_germ (hG : GaugeVariation G) (s : ℝ) (r : Space3) :
    ∀ᶠ q : Four in 𝓝 ((0 : ℝ),r), ∀ n : ℕ, ContDiffAt ℝ n (offsetChart G s) q := by
  have hp : offsetPoint G s (0,r) ∈ new := offsetPoint_zero s r ▸ basePoint_mem hG r
  have h₁ : ∀ᶠ q : Four in 𝓝 ((0 : ℝ),r), q.1 ∈ G.domain :=
    continuousAt_fst.eventually (G.domainOpen.mem_nhds G.zero_mem)
  have h₂ := (offsetPoint_smooth (G := G) s (q := (0,r)) G.zero_mem 1).continuousAt.eventually
    ((baseOverlap G).newOpen.mem_nhds hp)
  filter_upwards [h₁,h₂] with q hq hq'
  exact offsetChart_smooth_of_mem s hq hq'

private theorem continuousAt_jacobian {f : Four → Four} {x : Four}
    (hf : ContDiffAt ℝ 2 f x) : ContinuousAt (jacobian f) x := by
  have h := (hf.fderiv_right (m := 1) (by norm_num)).continuousAt
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  simpa only [jacobian, matrixOf_apply, Function.comp_def, coordinate_apply] using
    (coordinate i).continuous.continuousAt.comp (h.clm_apply (continuousAt_const (y := unit4 j)))

theorem posDef_eventually {M : Four → Mat3} {q : Four}
    (hM : ContinuousAt M q) (hP : (M q).PosDef)
    (hS : ∀ᶠ x in 𝓝 q, (M x).IsSymm) :
    ∀ᶠ x in 𝓝 q, (M x).PosDef := by
  let Q : Mat3 × Space3 → ℝ := fun z => star (z.2 : Axis → ℝ) ⬝ᵥ (z.1 *ᵥ (z.2 : Axis → ℝ))
  have hval (i : Axis) : Continuous (fun z : Mat3 × Space3 => z.2 i) :=
    (EuclideanSpace.proj i).continuous.comp continuous_snd
  have hEntry (i j : Axis) : Continuous (fun z : Mat3 × Space3 => z.1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  have hQ : Continuous Q := by
    simp only [Q, dotProduct, Matrix.mulVec, star_trivial]
    exact continuous_finsetSum Finset.univ fun i _ => (hval i).mul
      (continuous_finsetSum Finset.univ fun j _ => (hEntry i j).mul (hval j))
  have hq (v : Space3) (hv : v ∈ Metric.sphere (0 : Space3) 1) :
      ∀ᶠ z : Four × Space3 in 𝓝 (q,v), 0 < Q (M z.1,z.2) := by
    have hV : v ≠ 0 := by
      intro he
      simp [he] at hv
    have hpos : 0 < Q (M q,v) :=
      hP.dotProduct_mulVec_pos fun he => hV (by ext i; exact congrFun he i)
    have hc : ContinuousAt (fun z : Four × Space3 => (M z.1,z.2)) (q,v) :=
      (hM.comp continuousAt_fst).prodMk continuousAt_snd
    exact (hQ.continuousAt.comp hc).eventually (Ioi_mem_nhds hpos)
  have hnear := (isCompact_sphere (0 : Space3) 1).eventually_forall_of_forall_eventually
    (x₀ := q) (P := fun x v => 0 < Q (M x,v)) hq
  filter_upwards [hnear,hS] with x hx hs
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hs)
  intro v hv
  let w : Space3 := WithLp.toLp 2 v
  have hw : w ≠ 0 := fun he => hv (by ext i; exact congrArg (fun y : Space3 => y i) he)
  let k : ℝ := ‖w‖⁻¹
  have hk : 0 < k := inv_pos.mpr (norm_pos_iff.mpr hw)
  have hu : k • w ∈ Metric.sphere (0 : Space3) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hk.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)
  have hp := hx _ hu
  change 0 < star (k • v) ⬝ᵥ (M x *ᵥ (k • v)) at hp
  simp only [star_trivial, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hp ⊢
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp hk.le) hk.le

/-- A positive time speed gives a regular local Einstein–scalar development
for the offset chart on one open neighborhood of the marked point. -/
theorem offsetDevelopment_local (hG : GaugeVariation G) (s : ℝ) (r : Space3)
    (hs : 0 < s + (gaugeVelocity G r).1) :
    ∃ U : Set Four, IsOpen U ∧ (0,r) ∈ U ∧ Set.MapsTo (offsetChart G s) U new ∧
      (∀ n : ℕ, ContDiffOn ℝ n (offsetChart G s) U) ∧
      (∀ q ∈ U, 0 < (jacobian (offsetChart G s) q).det) ∧
      RegularOn (offsetDevelopment G s) U ∧
      (∀ q ∈ U, fieldEq c (offsetDevelopment G s).1 (offsetDevelopment G s).2 q = 0) := by
  let x : Four := (0,r)
  let L := offsetChart G s
  let K := pullback u Z
  let A := offsetDevelopment G s
  have ho := baseOverlap G
  have hLoc := offsetChart_smooth_germ hG s r
  have hIm : ∀ᶠ q in 𝓝 x, L q ∈ new := by
    apply (offsetChart_smooth hG s r 1).continuousAt.eventually
    rw [offsetChart_zero hG]
    exact ho.newOpen.mem_nhds (basePoint_mem hG r)
  have hDet : ∀ᶠ q in 𝓝 x, 0 < (jacobian L q).det := by
    have h := continuous_id.matrix_det.continuousAt.comp (continuousAt_jacobian (offsetChart_smooth hG s r 2))
    have hp : 0 < (jacobian L x).det := by
      change 0 < (jacobian (offsetChart G s) (0,r)).det
      rwa [offsetChart_jacobian_det hG]
    exact h.eventually (Ioi_mem_nhds hp)
  have hK {q : Four} (hq : q ∈ new) (n : ℕ) : ContDiffAt ℝ n K.1 q :=
    QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mpr fun i j =>
      (ho.moved.metric i j n).contDiffAt (ho.newOpen.mem_nhds hq)
  have hA {q : Four} (hq : L q ∈ new) (hL : ∀ n : ℕ, ContDiffAt ℝ n L q) (n : ℕ) :
      ContDiffAt ℝ n A.1 q :=
    QG.Scalar.Geometry.pullMetric_smoothAt (hL (n+1)) (hK hq n)
  have hSym {q : Four} (hq : L q ∈ new) : (A.1 q).IsSymm := by
    change (pullMetric L K.1 q)ᵀ = pullMetric L K.1 q
    have h : (K.1 (L q))ᵀ = K.1 (L q) := (ho.moved.signature (L q) hq).1.eq
    simp only [pullMetric, Matrix.transpose_mul, Matrix.transpose_transpose, h, Matrix.mul_assoc]
  have hBlock : (spatialBlock (A.1 x)).PosDef := by
    rw [show spatialBlock (A.1 x) = spatialBlock (K.1 (basePoint u p r)) from
      offsetDevelopment_spatialBlock_zero hG s r]
    exact (ho.moved.signature _ (basePoint_mem hG r)).2.1
  have hABlock : ContinuousAt (fun q => spatialBlock (A.1 q)) x := by
    have hh := QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mp
      (hA hIm.self_of_nhds hLoc.self_of_nhds 1)
    exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hh i.succ j.succ).continuousAt
  have hPos := posDef_eventually hABlock hBlock
    (hIm.mono fun _ hq => (hSym hq).submatrix Fin.succ)
  have hAll : ∀ᶠ q in 𝓝 x, (∀ n : ℕ, ContDiffAt ℝ n L q) ∧ L q ∈ new ∧
      0 < (jacobian L q).det ∧ (spatialBlock (A.1 q)).PosDef := hLoc.and (hIm.and (hDet.and hPos))
  obtain ⟨U, hSub, hU, hx⟩ := mem_nhds_iff.mp hAll
  have hMap : Set.MapsTo L U new := fun _ hq => (hSub hq).2.1
  have hSmooth (n : ℕ) : ContDiffOn ℝ n L U := fun _ hq => ((hSub hq).1 n).contDiffWithinAt
  have hJ (q : Four) (hq : q ∈ U) : 0 < (jacobian L q).det := (hSub hq).2.2.1
  have hKφ (n : ℕ) := ho.moved.scalar n
  have hKsolved (q : Four) (hq : q ∈ new) : fieldEq c K.1 K.2 q = 0 := by
    have hU0 := (G.overlap 0 G.zero_mem).1.toSmoothChange
    rw [G.base.2.1] at hU0
    exact properCovariantOn hU0 ho q hq (ho.constrained _ (ho.maps hq))
  refine ⟨U,hU,hx,hMap,hSmooth,hJ,⟨?_,?_,?_⟩,?_⟩
  · intro i j n q hq
    exact ((QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mp
      (hA (hMap hq) (hSub hq).1 n)) i j).contDiffWithinAt
  · intro n
    exact (hKφ n).comp (hSmooth n) hMap
  · intro q hq
    have hKneg := (ho.moved.signature _ (hMap hq)).2.2
    refine ⟨hSym (hMap hq), (hSub hq).2.2.2, ?_⟩
    change (pullMetric L K.1 q).det < 0
    rw [pullMetric, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hJ q hq) hKneg) (hJ q hq)
  · intro q hq
    exact QG.Scalar.Geometry.fieldEq_pullback_on (c := c) (u := L) (g := K.1) (φ := K.2)
      hU ho.newOpen hq (hMap hq) (hSmooth 3)
      (fun z hz => (hK hz 2).contDiffWithinAt) (hKφ 2)
      (fun z hz => (ho.moved.signature z hz).1.eq) (isUnit_iff_ne_zero.mpr (hJ q hq).ne')
      (isUnit_iff_ne_zero.mpr (ho.moved.signature _ (hMap hq)).2.2.ne) (hKsolved _ (hMap hq))

end ProperGauge
end QG.Scalar.Integration
