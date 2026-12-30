import QG.Scalar.Geometry.Spacetime.VerticalBoundaryExtension

/-! A smooth transport flow yields a smooth boundary germ with the prescribed Jacobian. -/

noncomputable section
open Filter Set Matrix Metric
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment Gauge

private theorem jacobian_contDiffAt_nat {f : Four → Four} {p : Four} {n : ℕ}
    (hf : ContDiffAt ℝ (↑(n+1) : ℕ∞ω) f p) : ContDiffAt ℝ n (jacobian f) p := by
  apply ADM.contDiffAt_metric_iff.mpr
  intro i j
  have hc : ContDiffAt ℝ n (fderiv ℝ f) p := hf.fderiv_right (by exact_mod_cast le_rfl)
  have he : ContDiffAt ℝ n (fun q => coordinate i (fderiv ℝ f q (unit4 j))) p :=
    (coordinate i).contDiff.contDiffAt.comp _ (hc.clm_apply contDiffAt_const)
  simpa only [coordinate_apply,jacobian,matrixOf_apply] using he

private theorem OpenComparison.verticalState_contDiffAt_nat {A B : Wait} (P : OpenComparison A B)
    (n : ℕ) {q : Four} (hq : q ∈ P.source) : ContDiffAt ℝ n P.verticalState q := by
  have hN := P.source_open.mem_nhds hq
  exact contDiff_id.contDiffAt.prodMk
    (((P.smooth n).1.contDiffAt hN).prodMk (jacobian_contDiffAt_nat ((P.smooth (n+1)).1.contDiffAt hN)))

set_option maxHeartbeats 600000 in
/-- A jointly smooth local transport flow gives a smooth extension of the
identification, whose derivative at the paired point is the cluster Jacobian. -/
theorem Identification.exists_smooth_boundary_orbit_of_flow {c : Constants} {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} (F : Identification A B σ)
    (hA : SolvedWait c A) (hB : SolvedWait c B)
    (hIA : OrdConnected A.times)
    (hVert : ∀ q : Four, q.1 ∈ A.times → metricPair (A.metric q) (1,0) (1,0) < 0)
    (hBs : ∀ q : Four, q.1 ∈ B.times → (B.metric q)ᵀ = B.metric q)
    {p : ℕ → Four} {u v : Four} {J : Tensor} (hp : ∀ n, p n ∈ F.source)
    (hu : Tendsto p atTop (𝓝 u)) (hv : Tendsto (F.toFun ∘ p) atTop (𝓝 v))
    (hJ : Tendsto (jacobian F.toFun ∘ p) atTop (𝓝 J))
    (huD : u ∈ A.domain O) (huOut : u ∉ F.source)
    {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ) {Φ : VerticalState × ℝ → VerticalState}
    (hΦ : VerticalFlowOn A B (ball ((u,v,J) : VerticalState) ρ) (Ioo (-τ) τ) Φ)
    (hΦC : ContDiffOn ℝ ∞ Φ (ball ((u,v,J) : VerticalState) ρ ×ˢ Ioo (-τ) τ)) :
    ∃ (U : Set Four) (H : Four → Four) (V : Four → VerticalState),
      IsOpen U ∧ u ∈ U ∧ ContDiffOn ℝ ∞ H U ∧
      H u = v ∧ EqOn H F.toFun (U ∩ F.source) ∧ jacobian H u = J ∧
      ContinuousOn V U ∧ EqOn H (fun q => (V q).2.1) U ∧ EqOn V (fun q => (q,H q,jacobian H q)) (U ∩ closure F.source) ∧
      ∀ s r, (s,r) ∈ U → HasDerivAt (fun t => V (t,r)) (verticalTransportField A B (V (s,r))) s := by
  let z : VerticalState := (u,v,J)
  let P := OpenComparison.ofIdentification F
  have hz : Tendsto (P.verticalState ∘ p) atTop (𝓝 z) :=
    hu.prodMk_nhds (hv.prodMk_nhds hJ)
  obtain ⟨a,U,hU,huU,hanchor,hW,hEq,hval⟩ :=
    Identification.vertical_boundary_extension_of_flow F hA hB hIA hVert hBs hp hu hz huD huOut
      hρ hτ hΦ hΦC.continuousOn
  let W := fun q : Four => (P.verticalState (a,q.2),q.1-a)
  let H := fun q => (Φ (W q)).2.1
  have hWs (n : ℕ) : ContDiffOn ℝ n W U := by
    intro q hq
    have hAnchor : (a,q.2) ∈ P.source := hanchor q hq
    have hC : ContDiffAt ℝ n (fun x : Four => (a,x.2)) q :=
      (contDiff_const.prodMk contDiff_snd).contDiffAt
    have hS : ContDiffAt ℝ n (fun x : Four => P.verticalState (a,x.2)) q :=
      ContDiffAt.fun_comp (g := P.verticalState) (f := fun x : Four => (a,x.2)) q
        (P.verticalState_contDiffAt_nat n hAnchor) hC
    exact (hS.prodMk (contDiff_fst.sub contDiff_const).contDiffAt).contDiffWithinAt
  have hHs : ContDiffOn ℝ ∞ H U := by
    apply contDiffOn_infty.mpr
    intro n
    exact (((contDiffOn_infty.mp hΦC n).comp (hWs n) hW).snd.fst)
  have hH : EqOn H F.toFun (U ∩ F.source) := fun q hq =>
    congrArg (fun x : VerticalState => x.2.1) (hEq hq)
  have hJu' : ContDiffAt ℝ 1 (jacobian H) u :=
    jacobian_contDiffAt_nat (n := 1)
      ((contDiffOn_infty.mp hHs 2).contDiffAt (hU.mem_nhds huU))
  have hJu : ContinuousAt (jacobian H) u := hJu'.continuousAt
  have hlim := hJu.tendsto.comp hu
  have hAgree : (jacobian H ∘ p) =ᶠ[atTop] (jacobian F.toFun ∘ p) := by
    filter_upwards [hu.eventually (hU.mem_nhds huU)] with k hk
    have hN := (hU.inter F.source_domain.isOpen).mem_nhds (show p k ∈ U ∩ F.source from ⟨hk,hp k⟩)
    have he : H =ᶠ[𝓝 (p k)] F.toFun := mem_of_superset hN hH
    exact congrArg matrixOf he.fderiv_eq
  let V := Φ ∘ W
  have hVC : ContinuousOn V U := hΦC.continuousOn.comp (hWs 0).continuousOn hW
  have hJC : ContinuousOn (jacobian H) U := fun q hq =>
    (jacobian_contDiffAt_nat (n := 0) ((contDiffOn_infty.mp hHs 1).contDiffAt
      (hU.mem_nhds hq))).continuousAt.continuousWithinAt
  have hPair : ContinuousOn (fun q => ((q,H q,jacobian H q) : VerticalState)) U :=
    continuousOn_id.prodMk (hHs.continuousOn.prodMk hJC)
  have hVeq : EqOn V (fun q => (q,H q,jacobian H q)) (U ∩ F.source) := by
    intro q hq
    have hE : H =ᶠ[𝓝 q] F.toFun :=
      mem_of_superset ((hU.inter F.source_domain.isOpen).mem_nhds hq) hH
    have hJq : jacobian H q = jacobian F.toFun q := congrArg matrixOf hE.fderiv_eq
    exact (hEq hq).trans (by simp only [OpenComparison.verticalState,
      OpenComparison.ofIdentification, hH hq,hJq])
  have hCl : U ∩ closure F.source ⊆ closure (U ∩ F.source) := by
    intro q hq
    apply mem_closure_iff_nhds.mpr
    intro N hN
    obtain ⟨w,hw,hwF⟩ := mem_closure_iff_nhds.mp hq.2 _ (inter_mem hN (hU.mem_nhds hq.1))
    exact ⟨w,hw.1,hw.2,hwF⟩
  have hVcl := hVeq.of_subset_closure (hVC.mono inter_subset_left)
    (hPair.mono inter_subset_left) (inter_subset_inter_right _ subset_closure) hCl
  refine ⟨U,H,V,hU,huU,hHs,congrArg (fun x : VerticalState => x.2.1) hval,hH,
    tendsto_nhds_unique_of_eventuallyEq hlim hJ hAgree,hVC,fun _ _ => rfl,hVcl,?_⟩
  intro s r hs
  have hWS := hW hs
  have ht : HasDerivAt (fun t : ℝ => t-a) 1 s := (hasDerivAt_id s).sub_const a
  have hD := ((hΦ _ hWS.1).2 (s-a) hWS.2).scomp s ht
  change HasDerivAt (fun t => V (t,r)) (1 • verticalTransportField A B (V (s,r))) s at hD
  rw [one_smul] at hD
  exact hD

set_option maxHeartbeats 600000 in
/-- A jointly smooth local transport flow gives a smooth extension of the
identification, whose derivative at the paired point is the cluster Jacobian. -/
theorem Identification.exists_smooth_boundary_image_of_flow {c : Constants} {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} (F : Identification A B σ)
    (hA : SolvedWait c A) (hB : SolvedWait c B)
    (hIA : OrdConnected A.times)
    (hVert : ∀ q : Four, q.1 ∈ A.times → metricPair (A.metric q) (1,0) (1,0) < 0)
    (hBs : ∀ q : Four, q.1 ∈ B.times → (B.metric q)ᵀ = B.metric q)
    {p : ℕ → Four} {u v : Four} {J : Tensor} (hp : ∀ n, p n ∈ F.source)
    (hu : Tendsto p atTop (𝓝 u)) (hv : Tendsto (F.toFun ∘ p) atTop (𝓝 v))
    (hJ : Tendsto (jacobian F.toFun ∘ p) atTop (𝓝 J))
    (huD : u ∈ A.domain O) (huOut : u ∉ F.source)
    {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ) {Φ : VerticalState × ℝ → VerticalState}
    (hΦ : VerticalFlowOn A B (ball ((u,v,J) : VerticalState) ρ) (Ioo (-τ) τ) Φ)
    (hΦC : ContDiffOn ℝ ∞ Φ (ball ((u,v,J) : VerticalState) ρ ×ˢ Ioo (-τ) τ)) :
    ∃ U : Set Four, ∃ H : Four → Four, IsOpen U ∧ u ∈ U ∧ ContDiffOn ℝ ∞ H U ∧
      H u = v ∧ EqOn H F.toFun (U ∩ F.source) ∧ jacobian H u = J := by
  obtain ⟨U,H,_,hU,huU,hH,hv,hEq,hJ,_⟩ := Identification.exists_smooth_boundary_orbit_of_flow F
    hA hB hIA hVert hBs hp hu hv hJ huD huOut hρ hτ hΦ hΦC
  exact ⟨U,H,hU,huU,hH,hv,hEq,hJ⟩

end QG.Scalar.Geometry
