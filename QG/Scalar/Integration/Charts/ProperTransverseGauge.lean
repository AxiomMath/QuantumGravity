import QG.Scalar.Integration.Charts.ProperFrozenTransverse
import QG.Scalar.Integration.Charts.LapseShiftLimit

/-! The relative velocity and smearing of the chart component of a transverse line. -/

noncomputable section

open Filter Matrix MeasureTheory
open scoped Topology

namespace QG.Scalar.Integration

open QG.ScalarModel QG.Canonical.ProperChange ProperGauge
open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply linear_expansion)

variable {c : Constants} {Z : Development} {u : OpenPartialHomeomorph Four Four}
  {old new : Set Four} {p : Four} {F : ConstrainedFamily c Z u old new p}

theorem baseSlice_mem (hF : SliceVariation F) (r : Space3) : basePoint u p r ∈ new := by
  simpa only [basePoint, F.base.2.1, F.base.2.2] using hF.inside.self_of_nhds r

def relativeFamily (F : ConstrainedFamily c Z u old new p) (q : ℝ × Four) : Four :=
  u.symm (F.changes q.1 q.2)

theorem relativeFamily_smooth (hF : SliceVariation F) (r : Space3) (n : ℕ) :
    ContDiffAt ℝ n (relativeFamily F) (0, basePoint u p r) := by
  let x := basePoint u p r
  have hO := baseOverlap F
  have hq := baseSlice_mem hF r
  have hC := (F.changeSmooth n).contDiffAt ((F.domainOpen.prod hO.newOpen).mem_nhds
    (show ((0 : ℝ), x) ∈ F.domain ×ˢ new from ⟨F.zero_mem, hq⟩))
  have hT : F.changes 0 x ∈ u.target := by rw [F.base.2.1]; exact hO.oldSubset (hO.maps hq)
  have hI := (F.overlap 0 F.zero_mem).1.smoothInverse n
  rw [F.base.2.1] at hI
  exact (hI.contDiffAt (u.open_target.mem_nhds hT)).comp (0,x) hC

private theorem parameterRate_smoothAt {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : ℝ × P → Four} {r : P} {n : ℕ}
    (h : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) f (0,r)) :
    ContDiffAt ℝ n (fun y => deriv (fun a => f (a,y)) 0) r := by
  have hV : ContDiffAt ℝ n (fun y : P => ((0 : ℝ),y)) r := contDiffAt_const.prodMk contDiffAt_id
  apply (((h.fderiv_right le_rfl).clm_apply (g := fun _ => (1,0)) contDiffAt_const).comp r hV).congr_of_eventuallyEq
  have hn := hV.continuousAt.eventually (h.eventually (by simp))
  filter_upwards [hn] with y hy
  have hi : HasDerivAt (fun a : ℝ => (a,y)) (1,0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 y)
  exact ((hy.differentiableAt (by positivity)).hasFDerivAt.comp_hasDerivAt 0 hi).deriv

/-- All finite spatial jets of the fixed-time relative chart velocity. -/
theorem fixedTimeChartVelocity_smooth (hF : SliceVariation F) (n : ℕ) :
    ContDiff ℝ n (fixedTimeChartVelocity F) := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  have hI : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1)
      (fun q : ℝ × Space3 => (q.1,basePoint u p q.2)) (0,r) :=
    contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)
  have hC := (relativeFamily_smooth hF r (n + 1)).comp (0,r) hI
  exact parameterRate_smoothAt (by simpa only [Nat.cast_add, Nat.cast_one] using hC)

theorem fixedTimeChartVelocity_hasDerivAt (hF : SliceVariation F) (r : Space3) :
    HasDerivAt (fun a => relativeFamily F (a,basePoint u p r)) (fixedTimeChartVelocity F r) 0 := by
  have hI : DifferentiableAt ℝ (fun a : ℝ => (a,basePoint u p r)) 0 :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  exact ((relativeFamily_smooth hF r 1).differentiableAt_one.comp 0 hI).hasDerivAt

/-- The raw infinitesimal chart variation is the base Jacobian applied to
its relative velocity. -/
theorem fixedTimeChartVelocity_baseDerivative (hF : SliceVariation F) (r : Space3) :
    fderiv ℝ u (basePoint u p r) (fixedTimeChartVelocity F r) =
      deriv (fun a => F.changes a (basePoint u p r)) 0 := by
  let x := basePoint u p r
  have hO := baseOverlap F
  have hx := baseSlice_mem hF r
  have hZ : relativeFamily F (0,x) = x := by
    change u.symm (F.changes 0 x) = x
    rw [F.base.2.1, u.left_inv (hO.newSubset hx)]
  have hU := (F.overlap 0 F.zero_mem).1.smooth 1
  rw [F.base.2.1] at hU
  have hd := (hU.contDiffAt (u.open_source.mem_nhds (hO.newSubset hx))).differentiableAt_one
  have hComp := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (fixedTimeChartVelocity_hasDerivAt hF r) hZ.symm
  have hDom := F.domainOpen.mem_nhds F.zero_mem
  have hEq : (fun a => F.changes a x) =ᶠ[𝓝 0] (u : Four → Four) ∘ fun a => relativeFamily F (a,x) := by
    filter_upwards [hDom] with a ha
    exact (u.right_inv (hO.oldSubset ((F.overlap a ha).2.maps hx))).symm
  exact (hComp.congr_of_eventuallyEq hEq).deriv.symm

/-- The transverse witness controls the spatial derivative of the raw
chart rate. In relative coordinates this is the derivative of the base
Jacobian applied to the relative rate. -/
theorem fixedTimeChartRawJacobian_tendsto_zero (hF : SliceVariation F) (v : Space3) :
    Tendsto (fun r => fderiv ℝ (fun y => fderiv ℝ u (basePoint u p y)
      (fixedTimeChartVelocity F y)) r v) (cocompact Space3) (𝓝 0) := by
  let Y : Four → Four := fun q => deriv (fun a => F.changes a q) 0
  have he : (fun y => fderiv ℝ u (basePoint u p y) (fixedTimeChartVelocity F y)) =
      Y ∘ basePoint u p := funext (fixedTimeChartVelocity_baseDerivative hF)
  rw [he]
  apply (F.infinitesimal.2 (0,v)).congr'
  filter_upwards [] with r
  have hC : ContDiffAt ℝ ((1 : WithTop ℕ∞) + 1) (fun q : ℝ × Four => F.changes q.1 q.2)
      (0,basePoint u p r) := by
    have hO := baseOverlap F
    have hq := (F.domainOpen.prod hO.newOpen).mem_nhds
      (show ((0 : ℝ), basePoint u p r) ∈ F.domain ×ˢ new from ⟨F.zero_mem, baseSlice_mem hF r⟩)
    simpa only [Nat.cast_ofNat, one_add_one_eq_two] using (F.changeSmooth 2).contDiffAt hq
  have hY : DifferentiableAt ℝ Y (basePoint u p r) :=
    (parameterRate_smoothAt (n := 1) hC).differentiableAt_one
  let I := (0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)
  have hI : HasFDerivAt (basePoint u p) I r := (hasFDerivAt_const _ r).prodMk (hasFDerivAt_id r)
  exact (DFunLike.congr_fun (hY.hasFDerivAt.comp r hI).fderiv v).symm

/-- Normal and tangential components of the isolated fixed-time chart velocity. -/
def fixedTimeChartSmearing (F : ConstrainedFamily c Z u old new p) : Potentials :=
  let g := (pullback u Z).1
  let X := fixedTimeChartVelocity F
  ⟨fun r => lapseOf (g (basePoint u p r)) * (X r).1,
    fun i r => (X r).2 i + shiftOf (g (basePoint u p r)) i * (X r).1⟩

private theorem det_smoothAt {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E} {n : WithTop ℕ∞}
    {g : E → Matrix ι ι ℝ} (hg : ∀ i j, ContDiffAt ℝ n (fun x => g x i j) q) :
    ContDiffAt ℝ n (fun x => (g x).det) q := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hg (σ i) i)

private theorem matrixInv_smoothAt {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E} {n : WithTop ℕ∞}
    {g : E → Matrix ι ι ℝ} (hg : ∀ i j, ContDiffAt ℝ n (fun x => g x i j) q)
    (hd : (g q).det ≠ 0) (i j : ι) : ContDiffAt ℝ n (fun x => (g x)⁻¹ i j) q := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((det_smoothAt hg).inv hd).mul (det_smoothAt ?_)
  intro k l
  by_cases hk : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simpa only [Matrix.updateRow_ne hk] using hg k l

private theorem inverseTime_eq (g : Tensor) : g⁻¹ 0 0 = (spatialBlock g).det / g.det := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp [Fin.succAbove_zero, spatialBlock, div_eq_mul_inv, mul_comm]

/-- The chart smearing has every finite order of spatial regularity. -/
theorem fixedTimeChartSmearing_smooth (hF : SliceVariation F) (n : ℕ) :
    ContDiff ℝ n (fixedTimeChartSmearing F).u ∧ ∀ i, ContDiff ℝ n ((fixedTimeChartSmearing F).Y i) := by
  let g : Space3 → Tensor := fun r => (pullback u Z).1 (basePoint u p r)
  let X := fixedTimeChartVelocity F
  have hX := fixedTimeChartVelocity_smooth hF n
  have hCoeff (r : Space3) : (∀ i j, ContDiffAt ℝ n (fun y => g y i j) r) ∧
      (g r).det < 0 ∧ 0 < (spatialBlock (g r)).det := by
    have hO := baseOverlap F
    have hx := baseSlice_mem hF r
    have hSig := hO.moved.signature _ hx
    exact ⟨fun i j => ((hO.moved.metric i j n).contDiffAt (hO.newOpen.mem_nhds hx)).comp r
      (contDiffAt_const.prodMk contDiffAt_id), hSig.2.2, hSig.2.1.det_pos⟩
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro r
    obtain ⟨hg, hneg, hpos⟩ := hCoeff r
    have h0 : (g r)⁻¹ 0 0 < 0 := inverseTime_eq _ ▸ div_neg_of_pos_of_neg hpos hneg
    have hN : ContDiffAt ℝ n (fun y => lapseOf (g y)) r :=
      (((matrixInv_smoothAt hg hneg.ne 0 0).inv h0.ne).neg).sqrt (neg_pos.mpr (inv_lt_zero.mpr h0)).ne'
    exact hN.mul hX.contDiffAt.fst
  · intro i
    apply contDiff_iff_contDiffAt.mpr
    intro r
    obtain ⟨hg, _, hpos⟩ := hCoeff r
    have hh (k l : Axis) : ContDiffAt ℝ n (fun y => spatialBlock (g y) k l) r := hg _ _
    have hV : ContDiffAt ℝ n (fun y => shiftOf (g y) i) r :=
      ContDiffAt.sum fun j _ => (matrixInv_smoothAt hh hpos.ne' i j).mul (hg 0 j.succ)
    exact ((EuclideanSpace.proj i).contDiff.contDiffAt.comp r hX.contDiffAt.snd).add
      (hV.mul hX.contDiffAt.fst)

private theorem spatialBlock_flat : spatialBlock flat4 = 1 := by
  ext i j
  rfl

private theorem flat4_det : flat4.det = -1 := by
  have h : flat4 = Matrix.diagonal (Fin.cases (-1) (fun _ : Axis => 1)) := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
    all_goals simp [flat4, assemble, Matrix.one_apply, Matrix.diagonal_apply,
      Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  rw [h, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp

/-- The chart lapse and shift vanish at the spatial end. Only the zeroth
order velocity limit and the Minkowski limit of the base metric are used. -/
theorem fixedTimeChartSmearing_tendsto_zero (hF : SliceVariation F) :
    Tendsto (fixedTimeChartSmearing F).u (cocompact Space3) (𝓝 0) ∧
      ∀ i, Tendsto ((fixedTimeChartSmearing F).Y i) (cocompact Space3) (𝓝 0) := by
  let g : Space3 → Tensor := fun r => (pullback u Z).1 (basePoint u p r)
  let B := fun M : Tensor => spatialBlock M
  have hg := movedMetric_tendsto_flat F
  have hX := fixedTimeChartVelocity_tendsto_zero hF
  have h0 : Tendsto (fun r => (fixedTimeChartVelocity F r).1) (cocompact Space3) (𝓝 0) :=
    continuous_fst.continuousAt.tendsto.comp hX
  have hB : Continuous B := continuous_matrix fun i j => continuous_apply_apply i.succ j.succ
  have hDet : Continuous (fun M : Tensor => M.det) := continuous_id.matrix_det
  have hDetB := continuous_id.matrix_det.comp hB
  have hL (M : Tensor) : lapseOf M = Real.sqrt (-((B M).det / M.det)⁻¹) := by
    rw [lapseOf, inverseTime_eq]
  have hRatio : (B flat4).det / flat4.det ≠ 0 := by simp [B, spatialBlock_flat, flat4_det]
  have hNc : ContinuousAt lapseOf flat4 := by
    simp only [show lapseOf = (fun M : Tensor => Real.sqrt (-((B M).det / M.det)⁻¹)) from funext hL]
    exact Real.continuous_sqrt.continuousAt.comp
      (((hDetB.continuousAt.div hDet.continuousAt (by rw [flat4_det]; norm_num)).inv₀ hRatio).neg)
  have hInv : ContinuousAt (fun M : Mat3 => M⁻¹) (B flat4) :=
    continuousAt_matrix_inv (B flat4) (by
      rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
      apply continuousAt_inv₀
      simp [B, spatialBlock_flat])
  have hVc (i : Axis) : ContinuousAt (fun M : Tensor => shiftOf M i) flat4 := by
    unfold shiftOf
    exact tendsto_finsetSum _ fun j _ =>
      ((continuous_apply_apply i j).continuousAt.comp (hInv.comp hB.continuousAt)).mul
        ((continuous_apply_apply 0 j.succ).continuousAt)
  constructor
  · change Tendsto (fun r => lapseOf (g r) * (fixedTimeChartVelocity F r).1) (cocompact Space3) (𝓝 0)
    simpa only [Function.comp_def, mul_zero] using (hNc.tendsto.comp hg).mul h0
  · intro i
    have hi : Tendsto (fun r => (fixedTimeChartVelocity F r).2 i) (cocompact Space3) (𝓝 0) :=
      ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousAt.tendsto.comp hX
    change Tendsto (fun r => (fixedTimeChartVelocity F r).2 i +
      shiftOf (g r) i * (fixedTimeChartVelocity F r).1) (cocompact Space3) (𝓝 0)
    simpa only [Function.comp_def, mul_zero, add_zero] using hi.add (((hVc i).tendsto.comp hg).mul h0)

/-- The scalar slot of the chart-only variation is generated by its relative smearing. -/
theorem fixedTimeChart_scalar_alignment (hF : SliceVariation F) (hTime : (movedMark u p).1 = p.1) :
    (sliceDerivative (fun a => frozenFamilySlice F F a 0)).2.2.1 =
      (sliceGenerator c (F.movedSlice 0) (fixedTimeChartSmearing F)).2.2.1 := by
  funext r
  let K := pullback u Z
  let q := basePoint u p r
  let X := fixedTimeChartVelocity F
  have hO := baseOverlap F
  have hq := baseSlice_mem hF r
  have hSig := hO.moved.signature q hq
  have hφ := ((hO.moved.scalar 1).contDiffAt (hO.newOpen.mem_nhds hq)).differentiableAt_one
  have hRel₀ : relativeFamily F (0,q) = q := by
    change u.symm (F.changes 0 q) = q
    rw [F.base.2.1, u.left_inv (hO.newSubset hq)]
  have hRate := hφ.hasFDerivAt.comp_hasDerivAt_of_eq 0 (fixedTimeChartVelocity_hasDerivAt hF r) hRel₀.symm
  have hCurve : (fun a => (frozenFamilySlice F F a 0).2.2.1 r) =ᶠ[𝓝 0]
      (fun a => K.2 (relativeFamily F (a,q))) := by
    filter_upwards [F.domainOpen.mem_nhds F.zero_mem] with a ha
    have hT := hO.oldSubset ((F.overlap a ha).2.maps hq)
    have he : u (u.symm (F.changes a q)) = F.changes a q := u.right_inv hT
    change (F.developments 0).2 (F.changes a ((F.marks 0).1,r)) = Z.2 (u (u.symm (F.changes a q)))
    rw [he, F.base.1, F.base.2.2, ← hTime]
    rfl
  change deriv (fun a => (frozenFamilySlice F F a 0).2.2.1 r) 0 = _
  rw [hCurve.deriv_eq, (show HasDerivAt (fun a => K.2 (relativeFamily F (a,q))) _ 0 from hRate).deriv]
  have hN : 0 < lapseOf (K.1 q) := by
    rw [lapseOf, inverseTime_eq]
    exact Real.sqrt_pos.mpr (neg_pos.mpr (inv_lt_zero.mpr (div_neg_of_pos_of_neg hSig.2.1.det_pos hSig.2.2)))
  have hv : Real.sqrt (spatialBlock (K.1 q)).det ≠ 0 :=
    (Real.sqrt_pos.mpr hSig.2.1.det_pos).ne'
  change _ = (fixedTimeChartSmearing F).u r *
    ((F.movedSlice 0).2.2.2 r /
      Real.sqrt ((sliceFields c (F.movedSlice 0)).metric c slicePotentials r).det) +
      ∑ i : Axis, (fixedTimeChartSmearing F).Y i r * partialD (F.movedSlice 0).2.2.1 i r
  rw [sliceFields_metric, F.movedSlice_zero]
  change fderiv ℝ K.2 q (X r) = lapseOf (K.1 q) * (X r).1 *
    (scalarPi K q / Real.sqrt (spatialBlock (K.1 q)).det) +
    ∑ i : Axis, ((X r).2 i + shiftOf (K.1 q) i * (X r).1) * partialD (K.2 ∘ basePoint u p) i r
  have hs (i : Axis) : partialD (K.2 ∘ basePoint u p) i r = d4 K.2 i.succ q := by
    let I := (0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)
    have hI : HasFDerivAt (basePoint u p) I r := (hasFDerivAt_const _ r).prodMk (hasFDerivAt_id r)
    exact DFunLike.congr_fun (hφ.hasFDerivAt.comp r hI).fderiv (axis i)
  simp_rw [hs]
  rw [linear_expansion, Fin.sum_univ_succ]
  change (X r).1 * d4 K.2 0 q + (∑ i : Axis, (X r).2 i * d4 K.2 i.succ q) = _
  unfold scalarPi
  have hCancel : lapseOf (K.1 q) * (X r).1 *
      (Real.sqrt (spatialBlock (K.1 q)).det / lapseOf (K.1 q) *
        (d4 K.2 0 q - ∑ i, shiftOf (K.1 q) i * d4 K.2 i.succ q) /
        Real.sqrt (spatialBlock (K.1 q)).det) =
      (X r).1 * (d4 K.2 0 q - ∑ i, shiftOf (K.1 q) i * d4 K.2 i.succ q) := by
    field_simp [hN.ne', hv]
  rw [hCancel]
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_sub]
  rw [show (∑ i : Axis, (X r).1 * (shiftOf (K.1 q) i * d4 K.2 i.succ q)) =
      ∑ i : Axis, shiftOf (K.1 q) i * (X r).1 * d4 K.2 i.succ q from
    Finset.sum_congr rfl fun i _ => by ring]
  ring

/-- The fixed-time chart contribution in the scalar configuration slot is
little-o of the inverse-square spatial weight on the actual moved slice. -/
theorem fixedTimeChart_scalar_weight_tendsto_zero (hF : SliceVariation F)
    (hTime : (movedMark u p).1 = p.1) :
    Tendsto (fun r => ScalarModel.bracket r ^ 2 *
      (sliceDerivative (fun a => frozenFamilySlice F F a 0)).2.2.1 r)
      (cocompact Space3) (𝓝 0) := by
  let A := F.movedSlice 0
  let m := fixedTimeChartSmearing F
  let w (r : Space3) := ScalarModel.bracket r ^ 2
  obtain ⟨hN, hY⟩ := fixedTimeChartSmearing_tendsto_zero hF
  obtain ⟨R, _, C, _, hE⟩ := movedSlice_exterior F
  obtain ⟨R', _, C', _, hD⟩ := movedSlice_lapse_derivative_exterior F
  have hRad (a : ℝ) : ∀ᶠ r : Space3 in cocompact Space3, a < ‖r‖ := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap]
    exact (eventually_gt_atTop a).mono fun _ ht _ hr => hr.symm ▸ ht
  have hπ : IsBoundedUnder (· ≤ ·) (cocompact Space3) (norm ∘ fun r => w r * A.2.2.2 r) := by
    refine ⟨C, eventually_map.mpr ((hRad R).mono fun r hr => ?_)⟩
    simpa only [Function.comp_apply, norm_mul, Real.norm_of_nonneg (sq_nonneg _), w] using
      (hE.scalarMomentum r hr).1
  have hφ (i : Axis) : IsBoundedUnder (· ≤ ·) (cocompact Space3)
      (norm ∘ fun r => w r * partialD A.2.2.1 i r) := by
    refine ⟨C', eventually_map.mpr ((hRad R').mono fun r hr => ?_)⟩
    simpa only [Function.comp_apply, norm_mul, Real.norm_of_nonneg (sq_nonneg _), w] using (hD r hr i).2.1
  have hB : Continuous (fun M : Tensor => spatialBlock M) :=
    continuous_matrix fun i j => continuous_apply_apply i.succ j.succ
  have hDet := continuous_id.matrix_det.comp hB
  have hRoot : Tendsto (fun r => Real.sqrt (A.1 r).det) (cocompact Space3) (𝓝 1) := by
    rw [show A = sliceData c (pullback u Z) (movedMark u p).1 from F.movedSlice_zero]
    simpa only [Function.comp_def, id_eq, basePoint, sliceData, QG.Canonical.Lab.sliceMetric, spatialBlock_flat,
      Matrix.det_one, Real.sqrt_one] using
      (Real.continuous_sqrt.comp hDet).continuousAt.tendsto.comp (movedMetric_tendsto_flat F)
  have hNormal : Tendsto (fun r => m.u r / Real.sqrt (A.1 r).det) (cocompact Space3) (𝓝 0) := by
    change Tendsto (m.u / (fun r => Real.sqrt (A.1 r).det)) (cocompact Space3) (𝓝 0)
    simpa only [zero_div] using hN.div hRoot one_ne_zero
  have h₀ := hNormal.zero_mul_isBoundedUnder_le hπ
  have h₁ := tendsto_finsetSum (Finset.univ : Finset Axis) fun i _ => (hY i).zero_mul_isBoundedUnder_le (hφ i)
  rw [fixedTimeChart_scalar_alignment hF hTime]
  have hSum := h₀.add h₁
  simp only [Finset.sum_const_zero, add_zero] at hSum
  apply hSum.congr'
  filter_upwards [] with r
  change _ = w r * (m.u r * (A.2.2.2 r / Real.sqrt ((sliceFields c A).metric c slicePotentials r).det) +
    ∑ i : Axis, m.Y i r * partialD A.2.2.1 i r)
  rw [sliceFields_metric, mul_add, Finset.mul_sum]
  simp only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, m]

/-- A fixed-time chart smearing can be tested against any actual qualifying
variation at the same base point, with its own overlap domains. -/
theorem fixedTimeChartGenerator_cutoff_tendsto (hF : SliceVariation F)
    {testOld testNew : Set Four} {T : ConstrainedFamily c Z u testOld testNew p}
    (hT : SliceVariation T) :
    Tendsto (fun n => ∫ r, shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n) r *
      pairingDensity (sliceGenerator c (T.movedSlice 0) (fixedTimeChartSmearing F)) T.movedTangent r)
      atTop (𝓝 0) := by
  obtain ⟨hN₀, hY₀⟩ := fixedTimeChartSmearing_tendsto_zero hF
  exact smearing_pairing_cutoff_tendsto hT (fixedTimeChartSmearing F)
    (fixedTimeChartSmearing_smooth hF 3).1 (fixedTimeChartSmearing_smooth hF 2).2 hN₀ hY₀

/-- The chart-only tangent has a vanishing signed cutoff pairing as soon
as its local ADM generator identity is supplied. -/
theorem fixedTimeChart_cutoff_tendsto_of_alignment (hF : SliceVariation F)
    (hA : sliceDerivative (fun a => frozenFamilySlice F F a 0) =
      sliceGenerator c (F.movedSlice 0) (fixedTimeChartSmearing F))
    {testOld testNew : Set Four} {T : ConstrainedFamily c Z u testOld testNew p}
    (hT : SliceVariation T) :
    Tendsto (fun n => ∫ r, shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n) r *
      pairingDensity (sliceDerivative (fun a => frozenFamilySlice F F a 0)) T.movedTangent r)
      atTop (𝓝 0) := by
  rw [hA, F.movedSlice_zero, ← T.movedSlice_zero]
  exact fixedTimeChartGenerator_cutoff_tendsto hF hT

end QG.Scalar.Integration
