import QG.Scalar.Geometry.Spacetime.BoundaryVerticalAccess

/-! Future orientation persists at the boundary of an extended comparison
inside the original wait domains. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment

set_option maxHeartbeats 300000

/-- A continuously differentiable extension takes each future timelike
vector at a relative closure point to a future timelike vector. The target
coordinate speed bound excludes a zero limiting time component. -/
theorem Identification.boundary_future_timelike {c : Constants} {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} (F : Identification A B σ)
    (hA : SolvedWait c A) (hB : SolvedWait c B) {U : Set Four} (hU : IsOpen U)
    {H : Four → Four} (hH : ContDiffOn ℝ 1 H U) (hEq : EqOn H F.toFun (U ∩ F.source))
    (hAT : U ⊆ A.times ×ˢ univ) (hBT : MapsTo H U (B.times ×ˢ univ))
    {C : ℝ} (hSpeed : CausalSpeedBound B C) {p : Four} (hp : p ∈ U ∩ closure F.source)
    {w : Four} (hTime : 0 < w.1) (hTimelike : metricPair (A.metric p) w w < 0) :
    let v := fderiv ℝ H p w
    0 < v.1 ∧ metricPair (B.metric (H p)) v v = metricPair (A.metric p) w w := by
  let D (q : Four) := fderiv ℝ H q w
  have hAt := hH.contDiffAt (hU.mem_nhds hp.1)
  have hD : ContinuousAt D p := (hAt.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hAc (i j : Index) : ContinuousAt (fun q => A.metric q i j) p :=
    (hA.metric_smooth i j).continuousOn.continuousAt
      ((hA.times_open.prod isOpen_univ).mem_nhds (hAT hp.1))
  have hBc (i j : Index) : ContinuousAt (fun q => B.metric q i j) (H p) :=
    (hB.metric_smooth i j).continuousOn.continuousAt
      ((hB.times_open.prod isOpen_univ).mem_nhds (hBT hp.1))
  let a (q : Four) := metricPair (A.metric q) w w
  let b (q : Four) := metricPair (B.metric (H q)) (D q) (D q)
  have hPair : ContinuousAt (fun q : Four => (q,w)) p :=
    continuousAt_id.prodMk continuousAt_const
  have hAcont : ContinuousAt a p := by
    let P (q : Four) := (q,w)
    let AForm (z : Four × Four) := metricPair (A.metric z.1) z.2 z.2
    have hForm : ContinuousAt AForm (P p) := metricPair_continuousAt_with_tangent hAc w
    exact ContinuousAt.comp (f := P) (g := AForm) hForm hPair
  have hBcont : ContinuousAt b p := by
    let P (q : Four) := (H q,D q)
    let BForm (z : Four × Four) := metricPair (B.metric z.1) z.2 z.2
    have hForm : ContinuousAt BForm (P p) := metricPair_continuousAt_with_tangent hBc (D p)
    exact ContinuousAt.comp (f := P) (g := BForm) hForm (hAt.continuousAt.prodMk hD)
  obtain ⟨x,hx,hxp⟩ := mem_closure_iff_seq_limit.mp hp.2
  have hEqual : ∀ᶠ n in atTop, a (x n) = b (x n) := by
    filter_upwards [hxp.eventually (hU.mem_nhds hp.1)] with n hn
    have hG : H =ᶠ[𝓝 (x n)] F.toFun := Filter.mem_of_superset
      ((hU.inter F.source_domain.isOpen).mem_nhds ⟨hn,hx n⟩) hEq
    simpa only [a,b,D,hEq ⟨hn,hx n⟩,hG.fderiv_eq] using F.isometry (x n) (hx n) w w
  have hMetric : b p = a p := tendsto_nhds_unique
    (hBcont.tendsto.comp hxp) ((hAcont.tendsto.comp hxp).congr' hEqual)
  have hNonneg : 0 ≤ (D p).1 := by
    apply (isClosed_Ici : IsClosed (Ici (0 : ℝ))).mem_of_tendsto (hD.fst.tendsto.comp hxp)
    have hNeg : ∀ᶠ n in atTop, a (x n) < 0 :=
      (hAcont.tendsto.comp hxp).eventually (isOpen_Iio.mem_nhds hTimelike)
    filter_upwards [hxp.eventually (hU.mem_nhds hp.1),hNeg] with n hn hna
    have hG : H =ᶠ[𝓝 (x n)] F.toFun := Filter.mem_of_superset
      ((hU.inter F.source_domain.isOpen).mem_nhds ⟨hn,hx n⟩) hEq
    change 0 ≤ (fderiv ℝ H (x n) w).1
    rw [hG.fderiv_eq]
    exact ((F.future (x n) (hx n) w hna).mp hTime).le
  have hPositive : 0 < (D p).1 := by
    by_contra! hNot
    have hz : (D p).1 = 0 := le_antisymm hNot hNonneg
    have hC := hSpeed (H p) (hBT hp.1).1 (D p) hNonneg (hMetric.trans_lt hTimelike).le
    rw [hz,mul_zero] at hC
    have hz' : D p = 0 := Prod.ext hz (norm_le_zero_iff.mp hC)
    have hAtZero (i : Index) : at4 (0 : Four) i = 0 := by
      refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
    have hZero : b p = 0 := by
      simp only [b,hz',metricPair,hAtZero,mul_zero,Finset.sum_const_zero]
    exact hTimelike.ne' (hMetric.symm.trans hZero).symm
  exact ⟨hPositive,hMetric⟩

end QG.Scalar.Geometry
