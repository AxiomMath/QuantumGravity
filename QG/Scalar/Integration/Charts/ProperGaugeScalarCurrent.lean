import QG.Scalar.Integration.Charts.ProperGaugeConfiguration
import QG.Scalar.Geometry.Spacetime.ScalarDivergence

/-! The time component of the scalar current on the actual marked gauge slice. -/

noncomputable section

open Filter Matrix
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Integration.ProperGauge

open QG.ScalarModel QG.Canonical.ProperChange
open QG.Scalar.Geometry.ADM (scalarCurrent scalarCurrent_differentiableAt)
open QG.Scalar.Geometry.Gauge
  (coordinate coordinate_apply linear_expansion matrixOf matrixOf_apply matrixOf_id pullMetric_eq)

variable {c : Constants} {Z : Development} {u : OpenPartialHomeomorph Four Four}
  {old new : Set Four} {p : Four} {G : ConstrainedFamily c Z u old new p}

/-- The time component of the transformed density is Cramer's determinant
with the original current in place of the time column. -/
theorem scalarCurrent_time_eq_det {g k : Metric4} {φ ψ : Function4} {q z : Four} {A : Tensor}
    (hA : 0 < A.det) (hg : (g q).det < 0)
    (hk : k z = Aᵀ * g q * A)
    (hψ : (fun i => d4 ψ i z) = Aᵀ *ᵥ (fun i => d4 φ i q)) :
    scalarCurrent k ψ 0 z =
      (A.updateCol 0 (fun i => scalarCurrent g φ i q)).det := by
  let d := fun i => d4 φ i q
  let C := fun i => scalarCurrent g φ i q
  have huA : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.ne'
  have huG : IsUnit (g q).det := isUnit_iff_ne_zero.mpr hg.ne
  have huK : IsUnit (k z).det := by
    rw [hk, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (huA.mul huG).mul huA
  have hprod : k z * (A⁻¹ * (g q)⁻¹) = Aᵀ := by
    rw [hk, Matrix.mul_assoc (Aᵀ * g q), Matrix.mul_nonsing_inv_cancel_left _ _ huA,
      Matrix.mul_nonsing_inv_cancel_right _ _ huG]
  have hInv : (k z)⁻¹ * Aᵀ = A⁻¹ * (g q)⁻¹ := by
    rw [← hprod, Matrix.nonsing_inv_mul_cancel_left _ _ huK]
  have hVec : (k z)⁻¹ *ᵥ (fun i => d4 ψ i z) = A⁻¹ *ᵥ (g q)⁻¹ *ᵥ d := by
    rw [hψ, Matrix.mulVec_mulVec, hInv, ← Matrix.mulVec_mulVec]
  have hdet : -(k z).det = A.det ^ 2 * (-(g q).det) := by
    rw [hk, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hm : massElement (k z) = A.det * massElement (g q) := by
    unfold massElement
    rw [hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos hA]
  have hC : C = massElement (g q) • ((g q)⁻¹ *ᵥ d) := rfl
  have hCramer := congrFun (A.det_smul_inv_mulVec_eq_cramer C huA) 0
  have hc : A.det * (A⁻¹ *ᵥ C) 0 = (A.updateCol 0 C).det := by
    simpa only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] using hCramer
  change massElement (k z) * ((k z)⁻¹ *ᵥ (fun i => d4 ψ i z)) 0 = (A.updateCol 0 C).det
  rw [hm, hVec, ← hc, hC, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_assoc _ _ _

private def relativeChart (G : ConstrainedFamily c Z u old new p) (q : ℝ × Four) : Four :=
  u.symm (G.changes q.1 q.2)

private def relativeJacobian (G : ConstrainedFamily c Z u old new p) (q : ℝ × Space3) : Tensor :=
  matrixOf (fderiv ℝ (fun z => relativeChart G (q.1, z)) (movingPoint G q))

private theorem relativeChart_smooth (hG : GaugeVariation G) (r : Space3) (n : ℕ) :
    ContDiffAt ℝ n (relativeChart G) (0, basePoint u p r) := by
  have ho := baseOverlap G
  have hq := basePoint_mem hG r
  have hMem : ((0 : ℝ), basePoint u p r) ∈ G.domain ×ˢ new := ⟨G.zero_mem, hq⟩
  have hU := (G.changeSmooth n).contDiffAt ((G.domainOpen.prod ho.newOpen).mem_nhds hMem)
  have hT : G.changes 0 (basePoint u p r) ∈ u.target := by
    rw [G.base.2.1]
    exact ho.oldSubset (ho.maps hq)
  have hi := (G.overlap 0 G.zero_mem).1.smoothInverse n
  rw [G.base.2.1] at hi
  exact (hi.contDiffAt (u.open_target.mem_nhds hT)).comp (0, basePoint u p r) hU

private theorem relativeJacobian_zero (hG : GaugeVariation G) (r : Space3) :
    relativeJacobian G (0, r) = 1 := by
  have he : (fun z => relativeChart G (0, z)) =ᶠ[𝓝 (basePoint u p r)] id := by
    have ho := baseOverlap G
    filter_upwards [ho.newOpen.mem_nhds (basePoint_mem hG r)] with z hz
    change u.symm (G.changes 0 z) = z
    rw [G.base.2.1, u.left_inv (ho.newSubset hz)]
  change matrixOf (fderiv ℝ (fun z => relativeChart G (0, z)) (movingPoint G (0, r))) = 1
  rw [movingPoint_zero, he.fderiv_eq, fderiv_id, matrixOf_id]

private theorem relativeChart_partial {a : ℝ} {z : Four}
    (h : DifferentiableAt ℝ (relativeChart G) (a, z)) :
    fderiv ℝ (fun y => relativeChart G (a, y)) z =
      (fderiv ℝ (relativeChart G) (a, z)).comp
        ((0 : Four →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Four)) := by
  have hi : HasFDerivAt (fun y : Four => (a, y))
      ((0 : Four →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Four)) z :=
    (hasFDerivAt_const a z).prodMk (hasFDerivAt_id z)
  exact (h.hasFDerivAt.comp z hi).fderiv

private def matrixOfCLM : (Four →L[ℝ] Four) →L[ℝ] Tensor :=
  ({ toFun := matrixOf
     map_add' := fun _ _ => Matrix.ext fun i j => by
       simp only [matrixOf_apply, ← coordinate_apply, Matrix.add_apply,
         _root_.add_apply, map_add]
     map_smul' := fun _ _ => Matrix.ext fun i j => by
       simp only [matrixOf_apply, ← coordinate_apply, Matrix.smul_apply,
         _root_.smul_apply, RingHom.id_apply, map_smul] } :
      (Four →L[ℝ] Four) →ₗ[ℝ] Tensor).toContinuousLinearMap

private theorem relativeJacobian_pos (hG : GaugeVariation G) (r : Space3) :
    ∀ᶠ a in 𝓝 (0 : ℝ), 0 < (relativeJacobian G (a, r)).det := by
  have hi : ContinuousAt (fun a : ℝ => (a, movingPoint G (a, r))) 0 :=
    continuousAt_id.prodMk (((movedMark_smoothAt (F := G) G.zero_mem 1).fst.continuousAt).prodMk
      continuousAt_const)
  have hi₀ : ((0 : ℝ), movingPoint G (0, r)) = (0, basePoint u p r) := by rw [movingPoint_zero]
  have hR := relativeChart_smooth hG r 2
  have hD := (hR.fderiv_right (m := 1) (by norm_num)).continuousAt
  have hJ : ContinuousAt (fun a : ℝ => relativeJacobian G (a, r)) 0 := by
    let J := (0 : Four →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Four)
    have hC : Continuous (fun L : ℝ × Four →L[ℝ] Four => matrixOfCLM (L.comp J)) :=
      matrixOfCLM.continuous.comp (continuous_id.clm_comp continuous_const)
    have hs := hC.continuousAt.comp_of_eq (hD.comp_of_eq hi hi₀)
      (by rfl : fderiv ℝ (relativeChart G) ((0 : ℝ), movingPoint G (0, r)) =
        fderiv ℝ (relativeChart G) ((0 : ℝ), movingPoint G (0, r)))
    apply hs.congr
    have hn := hR.eventually (by simp)
    rw [← hi₀] at hn
    filter_upwards [hi.eventually hn] with a ha
    change matrixOf ((fderiv ℝ (relativeChart G) (a, movingPoint G (a, r))).comp J) =
      matrixOf (fderiv ℝ (fun z => relativeChart G (a, z)) (movingPoint G (a, r)))
    exact (congrArg matrixOf (relativeChart_partial (ha.differentiableAt (by norm_num)))).symm
  have hc := (QG.Scalar.Geometry.ADM.det_differentiable _).continuousAt.comp hJ
  apply hc.eventually (eventually_gt_nhds ?_)
  simp only [Function.comp_apply, relativeJacobian_zero hG, Matrix.det_one, zero_lt_one]

/-- Replace the time column of the relative spatial derivative matrix by
the base scalar current evaluated at the actual moving point. -/
def scalarTimeColumns (G : ConstrainedFamily c Z u old new p) (a : ℝ) (r : Space3) : Tensor :=
  Matrix.of fun k => Fin.cases
    (scalarCurrent (pullback u Z).1 (pullback u Z).2 k (relativeSlice G (a, r)))
    (fun i => coordinate k (relativeSpatial G a r i))

private theorem scalarTimeColumns_eq_replace {a : ℝ} {r : Space3}
    (hv : DifferentiableAt ℝ (fun z => relativeChart G (a, z)) (movingPoint G (a, r))) :
    (relativeJacobian G (a, r)).updateCol 0
      (fun k => scalarCurrent (pullback u Z).1 (pullback u Z).2 k (relativeSlice G (a, r))) =
      scalarTimeColumns G a r := by
  ext k j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [scalarTimeColumns]
  · rw [updateCol_ne (Fin.succ_ne_zero i)]
    simp only [relativeJacobian, matrixOf_apply, ← coordinate_apply, scalarTimeColumns,
      Matrix.of_apply, Fin.cases_succ]
    have hι : HasFDerivAt (fun y : Space3 => movingPoint G (a, y))
        ((0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)) r :=
      (hasFDerivAt_const (movingPoint G (a, r)).1 r).prodMk (hasFDerivAt_id r)
    exact congrArg (coordinate k) (DFunLike.congr_fun (hv.hasFDerivAt.comp r hι).fderiv (axis i)).symm

/-- On the actual marked gauge germ the pulled back time current is the
determinant with the base current and the three relative spatial columns. -/
theorem scalarCurrent_time_germ (hG : GaugeVariation G) (r : Space3) :
    (fun a : ℝ => let A := pullback (G.changes a) (G.developments a)
      scalarCurrent A.1 A.2 0 (movingPoint G (a, r))) =ᶠ[𝓝 0]
      fun a => (scalarTimeColumns G a r).det := by
  let ho := baseOverlap G
  let K := pullback u Z
  have hPath : ContinuousAt (fun a : ℝ => (a, r)) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have hm : ContinuousAt (fun a : ℝ => (a, movingPoint G (a, r))) 0 :=
    continuousAt_id.prodMk (((movedMark_smoothAt (F := G) G.zero_mem 1).fst.continuousAt).prodMk
      continuousAt_const)
  have hmem := (relativeSlice_smooth hG r 1).continuousAt.eventually
    (ho.newOpen.mem_nhds (relativeSlice_zero hG r ▸ basePoint_mem hG r))
  have hReg := (relativeChart_smooth hG r 1).eventually (by simp)
  rw [← movingPoint_zero G r] at hReg
  filter_upwards [hG.fixed, G.domainOpen.mem_nhds G.zero_mem, hG.toSliceVariation.inside,
    hPath.eventually hmem, hm.eventually hReg, relativeJacobian_pos hG r] with a hfix ha hin hq
    hSmooth hDet
  let q := movingPoint G (a, r)
  let v := fun z => relativeChart G (a, z)
  let A := relativeJacobian G (a, r)
  let W := pullback (G.changes a) (G.developments a)
  have hQ : q ∈ new := hin r
  have hv : DifferentiableAt ℝ v q := hSmooth.differentiableAt_one.comp q
    ((differentiableAt_const (c := a)).prodMk differentiableAt_id)
  have hvq : v q ∈ new := hq
  have hu₀ := (G.overlap 0 G.zero_mem).1.smooth 1
  rw [G.base.2.1] at hu₀
  have hu := (hu₀.contDiffAt (u.open_source.mem_nhds (ho.newSubset hvq))).differentiableAt_one
  have hC := ((G.overlap a ha).1.smooth 1).contDiffAt
    ((G.changes a).open_source.mem_nhds ((G.overlap a ha).2.newSubset hQ))
  have hOld : G.changes a q ∈ old := (G.overlap a ha).2.maps hQ
  have hEq : (u : Four → Four) ∘ v =ᶠ[𝓝 q] (G.changes a : Four → Four) := by
    filter_upwards [hC.continuousAt.eventually (ho.oldOpen.mem_nhds hOld)] with z hz
    exact u.right_inv (ho.oldSubset hz)
  have hD : fderiv ℝ (G.changes a : Four → Four) q =
      (fderiv ℝ u (v q)).comp (fderiv ℝ v q) :=
    hEq.fderiv_eq.symm.trans (fderiv_comp q hu hv)
  have hMetric : W.1 q = Aᵀ * K.1 (v q) * A := by
    change W.1 q = QG.Scalar.Geometry.Gauge.pullMetric v K.1 q
    rw [pullMetric_eq]
    ext i j
    change metricPair ((G.developments a).1 (G.changes a q))
      (fderiv ℝ (G.changes a) q (unit4 i)) (fderiv ℝ (G.changes a) q (unit4 j)) =
      metricPair (K.1 (v q)) (fderiv ℝ v q (unit4 i)) (fderiv ℝ v q (unit4 j))
    rw [metricPair_pullback, ← hEq.eq_of_nhds, hD, hfix.1]
    rfl
  have hScalar : W.2 =ᶠ[𝓝 q] K.2 ∘ v := by
    filter_upwards [hEq] with z hz
    change (G.developments a).2 (G.changes a z) = Z.2 ((u ∘ v) z)
    rw [hz, hfix.1]
  have hd := ((ho.moved.scalar 1).contDiffAt (ho.newOpen.mem_nhds hvq)).differentiableAt_one
  have hGrad : (fun i => d4 W.2 i q) = Aᵀ *ᵥ (fun i => d4 K.2 i (v q)) := by
    funext i
    rw [d4, hScalar.fderiv_eq, fderiv_comp q hd hv]
    change fderiv ℝ K.2 (v q) (fderiv ℝ v q (unit4 i)) = _
    rw [linear_expansion]
    simp only [A, relativeJacobian, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      matrixOf_apply, d4, smul_eq_mul, v, q]
  have hsign := (ho.moved.signature (v q) hvq).2.2
  change scalarCurrent W.1 W.2 0 q = _
  rw [scalarCurrent_time_eq_det hDet hsign hMetric hGrad]
  exact congrArg Matrix.det (scalarTimeColumns_eq_replace hv)

private def fixedTimeColumns (G : ConstrainedFamily c Z u old new p) (a : ℝ) (r : Space3) : Tensor :=
  Matrix.of fun k => Fin.cases (if k = 0 then 1 else 0)
    (fun i => coordinate k (relativeSpatial G a r i))

private def spatialColumnRate (G : ConstrainedFamily c Z u old new p) (r : Space3) : Tensor :=
  Matrix.of fun k => Fin.cases 0 (fun i => coordinate k (fderiv ℝ (gaugeVelocity G) r (axis i)))

private theorem fixedTimeColumns_zero (hG : GaugeVariation G) (r : Space3) :
    fixedTimeColumns G 0 r = 1 := by
  ext k j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [fixedTimeColumns, Matrix.one_apply]
  · have he := congrArg (fun M : Tensor => M k i.succ) matrixOf_id
    simpa only [fixedTimeColumns, Matrix.of_apply, Fin.cases_succ, relativeSpatial_zero hG,
      matrixOf_apply, ContinuousLinearMap.id_apply, coordinate_apply] using he

private theorem fixedTimeColumns_rate (hG : GaugeVariation G) (r : Space3) :
    HasDerivAt (fun a => fixedTimeColumns G a r) (spatialColumnRate G r) 0 := by
  let E : (Index → Index → ℝ) ≃L[ℝ] Tensor :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have he (k j : Index) : HasDerivAt (fun a => fixedTimeColumns G a r k j)
      (spatialColumnRate G r k j) 0 := by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact hasDerivAt_const 0 _
    · exact (coordinate k).hasFDerivAt.comp_hasDerivAt 0 (relativeSpatial_deriv hG r i)
  exact E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_pi.mpr fun k => hasDerivAt_pi.mpr (he k))

private theorem det_at_one_rate (D : Tensor) :
    (fderiv ℝ (fun M : Tensor => M.det) 1) D = D.trace := by
  let P : Polynomial ℝ :=
    (1 + (Polynomial.X : Polynomial ℝ) • D.map Polynomial.C).det
  have hP (a : ℝ) : P.eval a = (1 + a • D).det := by
    change (Polynomial.evalRingHom a) _ = _
    rw [(Polynomial.evalRingHom a).map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, map_add, map_mul]
    change ((1 : Matrix Index Index (Polynomial ℝ)) i j).eval a +
      (Polynomial.X : Polynomial ℝ).eval a * (Polynomial.C (D i j)).eval a = _
    simp only [Matrix.one_apply, Polynomial.eval_X, Polynomial.eval_C]
    split <;> simp
  have hd : HasDerivAt (fun a : ℝ => (1 + a • D).det) D.trace 0 := by
    have h := P.hasDerivAt 0
    rw [show P.derivative.eval 0 = D.trace from Matrix.derivative_det_one_add_X_smul D] at h
    exact h.congr_of_eventuallyEq (.of_forall fun a => (hP a).symm)
  have hA := ((hasDerivAt_id (0 : ℝ)).smul_const D).const_add (1 : Tensor)
  simp only [id_eq, one_smul] at hA
  have hLin := (QG.Scalar.Geometry.ADM.det_differentiable (1 : Tensor)).hasFDerivAt
  exact (hLin.comp_hasDerivAt_of_eq 0 hA (by simp)).unique hd

theorem determinant_replacement_rate {B : ℝ → Tensor} {D : Tensor}
    {C : ℝ → Index → ℝ} {V : Index → ℝ}
    (hB : HasDerivAt B D 0) (hB₀ : B 0 = 1)
    (hC : ∀ k, HasDerivAt (fun a => C a k) (V k) 0) :
    HasDerivAt (fun a => ((B a).updateCol 0 (C a)).det)
      (D.trace * C 0 0 + (V 0 - (D *ᵥ C 0) 0)) 0 := by
  have hLin := (QG.Scalar.Geometry.ADM.det_differentiable (1 : Tensor)).hasFDerivAt
  have hD : HasDerivAt (fun a => (B a).det) D.trace 0 :=
    (hLin.comp_hasDerivAt_of_eq 0 hB hB₀.symm).congr_deriv (det_at_one_rate D)
  have hUnity : (B 0).det = 1 := by rw [hB₀, Matrix.det_one]
  have hInv : HasDerivAt (fun a => (B a)⁻¹) (-D) 0 := by
    have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : Tensorˣ)).comp_hasDerivAt_of_eq 0 hB hB₀.symm
    have he : (-ContinuousLinearMap.mulLeftRight ℝ Tensor (↑(1 : Tensorˣ)⁻¹) (↑(1 : Tensorˣ)⁻¹)) D =
        -D := by
      simp [ContinuousLinearMap.mulLeftRight_apply]
    rw [he] at hi
    exact hi.congr_of_eventuallyEq (.of_forall fun a => Matrix.nonsing_inv_eq_ringInverse (B a))
  have hInvE (k : Index) : HasDerivAt (fun a => (B a)⁻¹ 0 k) (-(D 0 k)) 0 := by
    let e : Tensor →L[ℝ] ℝ :=
      ({ toFun := fun M => M 0 k
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : Tensor →ₗ[ℝ] ℝ).toContinuousLinearMap
    exact e.hasFDerivAt.comp_hasDerivAt 0 hInv
  have hI₀ : (B 0)⁻¹ = 1 := by simp [hB₀]
  have hProduct : HasDerivAt (fun a => ((B a)⁻¹ *ᵥ C a) 0) (V 0 - (D *ᵥ C 0) 0) 0 := by
    have h := HasDerivAt.sum (u := Finset.univ) fun k _ => (hInvE k).mul (hC k)
    have hf : (∑ k : Index, (fun a => (B a)⁻¹ 0 k) * fun a => C a k) =
        fun a => ((B a)⁻¹ *ᵥ C a) 0 := by
      funext a
      simp only [Finset.sum_apply, Pi.mul_apply, Matrix.mulVec, dotProduct]
    rw [hf] at h
    simpa [Matrix.mulVec, dotProduct, hI₀, Matrix.one_apply, Finset.sum_add_distrib, neg_mul,
      Finset.sum_neg_distrib, ite_mul, sub_eq_add_neg, add_comm] using h
  have h := hD.mul hProduct
  simp only [hUnity, hI₀, Matrix.one_mulVec, one_mul] at h
  apply h.congr_of_eventuallyEq
  have hpos := hD.continuousAt.eventually (eventually_gt_nhds (show 0 < (B 0).det by rw [hUnity]; exact one_pos))
  filter_upwards [hpos] with a ha
  have hc := congrFun ((B a).det_smul_inv_mulVec_eq_cramer (C a) (isUnit_iff_ne_zero.mpr ha.ne')) 0
  change ((B a).updateCol 0 (C a)).det = (B a).det * ((B a)⁻¹ *ᵥ C a) 0
  simpa only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] using hc.symm

/-- The rate of the time current on the actual marked gauge slice.
The first term differentiates the base current at the moving point.
The remaining terms come from the three moving spatial columns. -/
theorem scalarCurrent_time_deriv (hG : GaugeVariation G) (r : Space3) :
    let K := pullback u Z
    let q := basePoint u p r
    let X := gaugeVelocity G
    HasDerivAt (fun a : ℝ => let A := pullback (G.changes a) (G.developments a)
      scalarCurrent A.1 A.2 0 (movingPoint G (a, r)))
      (fderiv ℝ (scalarCurrent K.1 K.2 0) q (X r) +
        scalarCurrent K.1 K.2 0 q * (∑ i : Axis, partialD (fun y => (X y).2 i) i r) -
        ∑ i : Axis, scalarCurrent K.1 K.2 i.succ q * partialD (fun y => (X y).1) i r) 0 := by
  intro K q X
  let C := fun (a : ℝ) (k : Index) => scalarCurrent K.1 K.2 k (relativeSlice G (a, r))
  let V := fun k => fderiv ℝ (scalarCurrent K.1 K.2 k) q (X r)
  have ho := baseOverlap G
  have hq := basePoint_mem hG r
  have hN := ho.newOpen.mem_nhds hq
  have hg : DifferentiableAt ℝ K.1 q := (QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mpr
    (fun k l => (ho.moved.metric k l 1).contDiffAt hN)).differentiableAt_one
  have hφ := (ho.moved.scalar 2).contDiffAt hN
  have hC (k : Index) : HasDerivAt (fun a => C a k) (V k) 0 := by
    have hd := (scalarCurrent_differentiableAt hg (ho.moved.signature q hq).2.2 hφ k).hasFDerivAt
    exact hd.comp_hasDerivAt_of_eq 0 (gaugeVelocity_deriv hG r) (relativeSlice_zero hG r).symm
  have h := determinant_replacement_rate (fixedTimeColumns_rate hG r)
    (fixedTimeColumns_zero hG r) hC
  have hCols (a : ℝ) :
      (fixedTimeColumns G a r).updateCol 0 (C a) = scalarTimeColumns G a r := by
    ext k j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [scalarTimeColumns, C, K]
    · simp [scalarTimeColumns, fixedTimeColumns, Fin.succ_ne_zero]
  simp only [hCols] at h
  apply (h.congr_of_eventuallyEq (scalarCurrent_time_germ hG r)).congr_deriv
  have hPart (k : Index) (i : Axis) :
      coordinate k (fderiv ℝ X r (axis i)) = partialD (fun y => at4 (X y) k) i r := by
    simp only [← coordinate_apply, partialD]
    exact (DFunLike.congr_fun ((coordinate k).hasFDerivAt.comp r
      (gaugeVelocity_differentiable hG r).hasFDerivAt).fderiv (axis i)).symm
  have hTrace : (spatialColumnRate G r).trace = ∑ i : Axis, partialD (fun y => (X y).2 i) i r := by
    rw [Matrix.trace, Fin.sum_univ_succ]
    simp only [Matrix.diag_apply, spatialColumnRate, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      zero_add]
    exact Finset.sum_congr rfl fun i _ => hPart i.succ i
  have hProd : ((spatialColumnRate G r) *ᵥ C 0) 0 =
      ∑ i : Axis, scalarCurrent K.1 K.2 i.succ q * partialD (fun y => (X y).1) i r := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [spatialColumnRate, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add,
      C, relativeSlice_zero hG]
    exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans
      (congrArg (fun d => scalarCurrent K.1 K.2 i.succ q * d) (hPart 0 i))
  rw [hTrace, hProd, show C 0 0 = scalarCurrent K.1 K.2 0 q from
    congrArg (scalarCurrent K.1 K.2 0) (relativeSlice_zero hG r)]
  dsimp only [V]
  ring

end QG.Scalar.Integration.ProperGauge
