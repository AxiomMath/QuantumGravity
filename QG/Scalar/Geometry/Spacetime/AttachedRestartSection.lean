import QG.Scalar.Geometry.Spacetime.PairedExteriorTransport
import QG.Scalar.Geometry.Spacetime.SpacelikeRestartLevel
import QG.Scalar.Geometry.Spacetime.BoundaryPatchExclusion

/-! Exterior trapping, paired contacts, and restart data for a local smooth
spacelike level. The local time-separation function remains a geometric input. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment Gauge

/-- Near an exterior extremum, a point strictly farther from the mark on
the same vertical line traps all its exterior predecessors in the prescribed
neighborhood. The predecessor set is compact by the global speed bound. -/
theorem exists_vertical_exterior_tip {c : Constants} {A : Wait}
    (h : MarkedCausalControl (c := c) A) {O : Set Space3} {U W : Set Four}
    (hU : IsSubdevelopment A O U) (hW : IsOpen W) {p : Four}
    (hpW : p ∈ W) (hpDom : p ∈ A.domain O) (hpOut : p ∉ U)
    (hExt : ∀ q ∉ U, (q,p) ∈ closure (towardsMarkedSliceGraph A) → q = p) :
    ∃ tip ∈ W, tip ∈ A.domain O ∧ tip ∉ U ∧ tip.2 = p.2 ∧
      ((A.time < p.1 ∧ p.1 < tip.1) ∨ (tip.1 < p.1 ∧ p.1 < A.time)) ∧
      (p,tip) ∈ towardsMarkedSliceGraph A ∧
      ∀ q ∉ U, (q,tip) ∈ closure (towardsMarkedSliceGraph A) → q ∈ W := by
  obtain ⟨V,hV,hpV,hVW,hTrap⟩ := exterior_trap_of_closed_causal_extremum
    h.speed_nonneg h.speed_bound hU.isOpen hW hpW hExt
  have hNe : p.1 ≠ A.time := fun he => hpOut (IsSubdevelopment.mem_of_domain_of_marked_date hU hpDom he)
  have hpT := (interior_subset hpDom).1
  have hNear : ∀ᶠ t : ℝ in 𝓝 p.1, (t,p.2) ∈ V ∩ A.domain O :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
      ((hV.inter isOpen_interior).mem_nhds ⟨hpV,hpDom⟩)
  have hVert : VerticalCausality A := fun p hp => (h.vertical p hp).le
  rcases lt_or_gt_of_ne hNe with hBelow | hAbove
  · obtain ⟨t,ht,htLess⟩ := ((eventually_nhdsWithin_of_eventually_nhds hNear :
      ∀ᶠ t : ℝ in 𝓝[<] p.1, (t,p.2) ∈ V ∩ A.domain O).and self_mem_nhdsWithin).exists
    have hPred : (p,(t,p.2)) ∈ towardsMarkedSliceGraph A :=
      ⟨hpT,Or.inr ⟨hBelow.le,vertical_reaches h.connected hVert (interior_subset ht.2).1 hpT htLess.le p.2⟩⟩
    exact ⟨(t,p.2),hVW ht.1,ht.2,fun hin => hpOut (hU.towardsSlice _ hin p hPred.1 hPred.2),
      rfl,Or.inr ⟨htLess,hBelow⟩,hPred,hTrap _ ht.1⟩
  · obtain ⟨t,ht,htMore⟩ := ((eventually_nhdsWithin_of_eventually_nhds hNear :
      ∀ᶠ t : ℝ in 𝓝[>] p.1, (t,p.2) ∈ V ∩ A.domain O).and self_mem_nhdsWithin).exists
    have hPred : (p,(t,p.2)) ∈ towardsMarkedSliceGraph A :=
      ⟨hpT,Or.inl ⟨hAbove.le,vertical_reaches h.connected hVert hpT (interior_subset ht.2).1 htMore.le p.2⟩⟩
    exact ⟨(t,p.2),hVW ht.1,ht.2,fun hin => hpOut (hU.towardsSlice _ hin p hPred.1 hPred.2),
      rfl,Or.inl ⟨hAbove,htMore⟩,hPred,hTrap _ ht.1⟩

/-- The local time-separation properties used to produce a spacelike restart.
Only the positive set needs smoothness. Strict increase is required along
nontrivial closed marked predecessors of a point with positive separation. -/
structure RestartTimeSeparation (A : Wait) (W : Set Four) (tip : Four) (τ : Four → ℝ) : Prop where
  continuous : ContinuousOn τ W
  smooth : ContDiffOn ℝ ∞ τ (W ∩ τ ⁻¹' Ioi 0)
  vertical : ∀ q ∈ W, 0 < τ q → fderiv ℝ τ q (1,0) ≠ 0
  spacelike : ∀ q ∈ W, 0 < τ q → ∀ w : Four, w ≠ 0 →
    fderiv ℝ τ q w = 0 → 0 < metricPair (A.metric q) w w
  precedes : ∀ q ∈ W, 0 < τ q → (q,tip) ∈ closure (towardsMarkedSliceGraph A)
  increases : ∀ q ∈ W, ∀ z ∈ W, 0 < τ z → q ≠ z →
    (q,z) ∈ closure (towardsMarkedSliceGraph A) → τ z < τ q

private theorem tendsto_image_of_extension {A B : Wait} {O O' : Set Space3}
    {σ : SliceIdentification O O'} (F : Identification A B σ) {W : Set Four}
    (hW : IsOpen W) {H : Four → Four} (hH : ContinuousOn H W)
    (hEq : EqOn H F.toFun (W ∩ F.source)) {z : Four} (hz : z ∈ W)
    {x : ℕ → Four} (hx : ∀ n, x n ∈ F.source) (hLim : Tendsto x atTop (𝓝 z)) :
    Tendsto (F.toFun ∘ x) atTop (𝓝 (H z)) := by
  have hImg := (hH.continuousAt (hW.mem_nhds hz)).tendsto.comp hLim
  apply hImg.congr'
  filter_upwards [hLim.eventually (hW.mem_nhds hz)] with n hn
  exact hEq ⟨hn,hx n⟩

/-- A continuous extension fixes the paired image of any exterior closure
point in its neighborhood. -/
theorem Identification.pairedExterior_of_extension {A B : Wait} {O O' : Set Space3}
    {σ : SliceIdentification O O'} (F : Identification A B σ) {W : Set Four}
    (hW : IsOpen W) {H : Four → Four} (hH : ContinuousOn H W)
    (hEq : EqOn H F.toFun (W ∩ F.source)) {z : Four} (hz : z ∈ W)
    (hzC : z ∈ closure F.source) (hzOut : z ∉ F.source) : (z,H z) ∈ pairedExterior F := by
  obtain ⟨x,hx,hLim⟩ := mem_closure_iff_seq_limit.mp hzC
  have hImg := tendsto_image_of_extension F hW hH hEq hz hx hLim
  have hOut : H z ∉ F.target := fun he => hzOut (pairedLimit_of_mem_target F hx hLim hImg he).1
  exact (mem_pairedExterior_iff (F := F)).mpr ⟨hzOut,hOut,x,hx,hLim,hImg⟩

/-- The trapped exterior maximum supplies a smooth spacelike restart graph.
Its contact remains exterior and extremal in both developments. The four
physical Cauchy fields match in the common graph coordinates. -/
theorem Identification.exists_paired_spacelike_restart {c : Constants} {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} (F : Identification A B σ)
    (hA : MarkedCausalControl (c := c) A) (hB : SolvedWait c B)
    (hTransport : PairedExteriorPredecessorTransport F)
    {W : Set Four} (hW : IsOpen W) (hWA : W ⊆ A.domain O)
    {H : Four → Four} (hH : ContDiffOn ℝ 2 H W) (hWB : MapsTo H W (B.domain O'))
    (hEq : EqOn H F.toFun (W ∩ F.source)) {tip : Four} (hTip : tip ∈ A.domain O)
    (hTrap : ∀ q ∉ F.source, (q,tip) ∈ closure (towardsMarkedSliceGraph A) → q ∈ W)
    {τ : Four → ℝ} (hTime : RestartTimeSeparation A W tip τ)
    {p : Four} (hpW : p ∈ W) (hpOut : p ∉ F.source) (hpτ : 0 < τ p) :
    ∃ (z : Four) (S : Set Space3) (f : Space3 → ℝ), z ∈ W ∧ (z,H z) ∈ pairedExterior F ∧
      (∀ q ∉ F.source, (q,z) ∈ closure (towardsMarkedSliceGraph A) → q = z) ∧
      (∀ q ∉ F.target, (q,H z) ∈ closure (towardsMarkedSliceGraph B) → q = H z) ∧
      IsOpen S ∧ z.2 ∈ S ∧ ContDiffOn ℝ ∞ f S ∧ f z.2 = z.1 ∧
      (∀ x ∈ S, (f x,x) ∈ W ∩ closure F.source ∧ ∀ v : Space3, v ≠ 0 →
        0 < metricPair (A.metric (f x,x)) (fderiv ℝ f x v,v) (fderiv ℝ f x v,v)) ∧
      let R := flattenRestartGraph f
      (commonSliceCoordinates S).matches
        (boundarySliceData (pullMetric R A.metric) (A.scalar ∘ R) 0)
        (boundarySliceData (pullMetric (H ∘ R) B.metric) (B.scalar ∘ H ∘ R) 0) := by
  let K := {q : Four | (q,tip) ∈ closure (towardsMarkedSliceGraph A)} ∩ F.sourceᶜ
  have hK : IsCompact K := (isCompact_towardsMarkedSliceGraph_closed_predecessors
    hA.speed_nonneg hA.speed_bound tip).inter_right F.source_domain.isOpen.isClosed_compl
  have hKW : K ⊆ W := fun _ hq => hTrap _ hq.2 hq.1
  obtain ⟨z,S,f,hzW,hzOut,hzPos,hMax,hS,hzS,hf,hzEq,hGraph⟩ :=
    exists_spacelike_restart_level_of_positive_smooth F.source_domain.isOpen hK hKW hW
      (by simp) hTime.continuous hTime.smooth hTime.vertical hTime.spacelike
      (fun q hq hOut hPos => ⟨hTime.precedes q hq hPos,hOut⟩) hpW hpOut hpτ
  have hzC : z ∈ closure F.source := by
    simpa only [hzEq,Prod.eta] using (hGraph z.2 hzS).1.2
  have hzPair := Identification.pairedExterior_of_extension F hW hH.continuousOn hEq hzW hzC hzOut
  have hExtA : ∀ q ∉ F.source, (q,z) ∈ closure (towardsMarkedSliceGraph A) → q = z := by
    intro q hqOut hqz
    by_contra hNe
    have hqt := hA.predecessor_trans (interior_subset hTip).1 hqz (hTime.precedes z hzW hzPos)
    have hqW := hTrap q hqOut hqt
    exact (hTime.increases q hqW z hzW hzPos hNe hqz).not_ge (hMax ⟨⟨hqt,hqOut⟩,hqOut⟩)
  have hExtB : ∀ q ∉ F.target, (q,H z) ∈ closure (towardsMarkedSliceGraph B) → q = H z := by
    intro q hqOut hqz
    obtain ⟨r,hr,hPred⟩ := (hTransport (z,H z) hzPair (hWA hzW) (hWB hzW)).2 q hqOut hqz
    have he := hExtA r hr.2.1 hPred.1
    subst r
    obtain ⟨_,_,x,hx,hLim,hImg⟩ := (mem_pairedExterior_iff (F := F)).mp hr
    exact tendsto_nhds_unique hImg (tendsto_image_of_extension F hW hH.continuousOn hEq hzW hx hLim)
  exact ⟨z,S,f,hzW,hzPair,hExtA,hExtB,hS,hzS,hf,hzEq,hGraph,
    Identification.boundary_graph_restart_matches F hA.solved hB hW hH hEq
      (fun q hq => ⟨(interior_subset (hWA hq)).1,mem_univ q.2⟩)
      (fun q hq => ⟨(interior_subset (hWB hq)).1,mem_univ (H q).2⟩)
      hS (hf.of_le (by simp)) (fun x hx => (hGraph x hx).1)⟩

/-- Given a compatible restart comparison through the paired contact,
restrict it to the common signed side. At an extremal contact its exterior
predecessor sets are singletons, so the restricted patch can be attached. -/
theorem Identification.IsFull.no_compatible_patch_at_paired_extrema {c : Constants} {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} {F : Identification A B σ}
    (hFull : F.IsFull) (hA : MarkedCausalControl (c := c) A) (hB : MarkedCausalControl (c := c) B)
    (P : OpenComparison A B) (hFP : (OpenComparison.ofIdentification F).Compatible P)
    (hPA : P.source ⊆ A.domain O) (hPB : P.target ⊆ B.domain O')
    (hFutureA : ∀ p ∈ P.source, ∀ w : Four, 0 ≤ w.1 → metricPair (A.metric p) w w ≤ 0 →
      0 ≤ (fderiv ℝ P.toFun p w).1)
    (hFutureB : ∀ p ∈ P.target, ∀ w : Four, 0 ≤ w.1 → metricPair (B.metric p) w w ≤ 0 →
      0 ≤ (fderiv ℝ P.invFun p w).1)
    {z : Four} (hz : z ∈ P.source) (hPair : (z,P.toFun z) ∈ pairedExterior F)
    (hExtA : ∀ q ∉ F.source, (q,z) ∈ closure (towardsMarkedSliceGraph A) → q = z)
    (hExtB : ∀ q ∉ F.target, (q,P.toFun z) ∈ closure (towardsMarkedSliceGraph B) → q = P.toFun z) : False := by
  have hCut {U V : Set Four} (hU : IsOpen U) (hV : IsOpen V)
      (hUP : U ⊆ P.source) (hVP : V ⊆ P.target) (hzU : z ∈ U) (hzV : P.toFun z ∈ V)
      (hSide : (∀ p ∈ U, A.time < p.1) ∧ (∀ q ∈ V, B.time < q.1) ∨
        (∀ p ∈ U, p.1 < A.time) ∧ (∀ q ∈ V, q.1 < B.time)) : False := by
    let Q := P.restrictOpen hU hV hUP hVP
    have hzQ : z ∈ Q.source := ⟨hzU,hzV⟩
    refine Identification.IsFull.no_trapped_exterior_patch hFull Q
      ⟨fun _ hp => hFP.1 ⟨hp.1,hUP hp.2.1⟩,fun _ hp => hFP.2 ⟨hp.1,hVP hp.2.1⟩⟩
      (fun _ hp => hPA (hUP hp.1)) (fun _ hp => hPB (hVP hp.1)) hA.connected hB.connected
      hA.speed_nonneg hB.speed_nonneg hA.speed_bound hB.speed_bound
      (fun p hp => hFutureA p (hUP hp.1)) (fun p hp => hFutureB p (hVP hp.1)) ?_
      hA.comp hB.comp hzQ hPair.2.1
      (fun q hq hqz => (hExtA q hq hqz).symm ▸ hzQ)
      (fun q hq hqz => (hExtB q hq hqz).symm ▸ Q.maps hzQ)
    exact hSide.imp (fun h p hp => ⟨h.1 p hp.1,h.2 (P.toFun p) hp.2⟩)
      (fun h p hp => ⟨h.1 p hp.1,h.2 (P.toFun p) hp.2⟩)
  obtain ⟨hu,hv,x,hx,hLim,hImg⟩ := (mem_pairedExterior_iff (F := F)).mp hPair
  have hSide := Identification.paired_exterior_time_side F hA.solved hA.connected hA.vertical
    hx hLim hImg (hPA hz) (hPB (P.maps hz)) hu hv
  rcases hSide with ⟨hAboveA,hAboveB⟩ | ⟨hBelowA,hBelowB⟩
  · exact hCut (P.source_open.inter (isOpen_Ioi.preimage continuous_fst))
      (P.target_open.inter (isOpen_Ioi.preimage continuous_fst)) inter_subset_left inter_subset_left
      ⟨hz,hAboveA⟩ ⟨P.maps hz,hAboveB⟩ (Or.inl ⟨fun _ h => h.2,fun _ h => h.2⟩)
  · exact hCut (P.source_open.inter (isOpen_Iio.preimage continuous_fst))
      (P.target_open.inter (isOpen_Iio.preimage continuous_fst)) inter_subset_left inter_subset_left
      ⟨hz,hBelowA⟩ ⟨P.maps hz,hBelowB⟩ (Or.inr ⟨fun _ h => h.2,fun _ h => h.2⟩)

end QG.Scalar.Geometry
