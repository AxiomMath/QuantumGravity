import QG.Scalar.Geometry.Spacetime.ClosedMarkedComposition
import QG.Scalar.Geometry.Spacetime.PairedBoundaryExtrema
import QG.Scalar.Geometry.Spacetime.PairedBoundaryTime

/-! Closed exterior predecessors transport across a paired boundary on the
bounded-speed waits. The proof moves the predecessor strictly toward the mark,
uses open endpoint stability on ordinary causal chains, and takes a compact limit. -/

noncomputable section
open Filter Set Metric
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields

/-- The clock and cone controls on a solved marked wait. -/
structure MarkedCausalControl {c : Constants} (A : Wait) where
  solved : SolvedWait c A
  connected : OrdConnected A.times
  speed : ℝ
  margin : ℝ
  speed_nonneg : 0 ≤ speed
  speed_le : speed ≤ 9
  margin_pos : 0 < margin
  speed_bound : CausalSpeedBound A speed
  vertical : ∀ p : Four, p.1 ∈ A.times → metricPair (A.metric p) (1,0) (1,0) < 0
  mixed : VerticalConeMargin A speed margin
  comp : ClosedCausalComposition A

theorem MarkedCausalControl.predecessor_mem_domain {c : Constants} {A : Wait}
    (h : MarkedCausalControl (c := c) A) {O : Set Space3} {U : Set Four}
    (hU : IsSubdevelopment A O U) {q p : Four} (hp : p ∈ A.domain O)
    (hqp : (q,p) ∈ closure (towardsMarkedSliceGraph A)) : q ∈ A.domain O :=
  closed_marked_predecessor_mem_domain h.solved h.connected h.speed_nonneg h.speed_le
    h.margin_pos h.speed_bound h.vertical h.mixed hU hp hqp

theorem MarkedCausalControl.predecessor_trans {c : Constants} {A : Wait}
    (h : MarkedCausalControl (c := c) A) {r q p : Four} (hp : p.1 ∈ A.times)
    (hrq : (r,q) ∈ closure (towardsMarkedSliceGraph A))
    (hqp : (q,p) ∈ closure (towardsMarkedSliceGraph A)) :
    (r,p) ∈ closure (towardsMarkedSliceGraph A) :=
  closed_marked_predecessor_trans h.solved h.connected h.speed_nonneg h.speed_le
    h.margin_pos h.speed_bound h.vertical h.mixed h.comp hp hrq hqp

theorem IsSubdevelopment.mem_of_domain_of_marked_date {A : Wait} {O : Set Space3} {U : Set Four}
    (hU : IsSubdevelopment A O U) {q : Four} (hq : q ∈ A.domain O) (ht : q.1 = A.time) : q ∈ U := by
  have he : (A.time,q.2) = q := Prod.ext ht.symm rfl
  have hx := (interior_subset hq).2 q.2 (Or.inl (he.symm ▸ Relation.ReflTransGen.refl))
  exact he ▸ hU.slice q.2 hx

/-- A marked causal segment with endpoint in the comparison stays in it
and maps to a marked segment on the other side. -/
theorem Identification.maps_marked_reaches {A B : Wait} {O O' : Set Space3}
    {σ : SliceIdentification O O'} (F : Identification A B σ)
    (hI : OrdConnected A.times) {C : ℝ} (hSpeed : CausalSpeedBound A C)
    (hVert : ∀ p : Four, p.1 ∈ A.times → metricPair (A.metric p) (1,0) (1,0) < 0)
    (hFuture : ∀ p ∈ F.source, ∀ v : Four, 0 ≤ v.1 → metricPair (A.metric p) v v ≤ 0 →
      0 ≤ (fderiv ℝ F.toFun p v).1)
    {q p : Four} (hp : p ∈ F.source) (hqp : (q,p) ∈ towardsMarkedSliceGraph A) :
    q ∈ F.source ∧ (F.toFun q,F.toFun p) ∈ towardsMarkedSliceGraph B := by
  have hq := F.source_domain.towardsSlice p hp q hqp.1 hqp.2
  have hDates (x : Four) (hx : x ∈ F.target) : x.1 ∈ B.times :=
    (interior_subset (F.target_domain.inside hx)).1
  have hpT := (interior_subset (F.source_domain.inside hp)).1
  let P := OpenComparison.ofIdentification F
  have hSide := Identification.image_time_of_vertical_trace F hI hVert hq
  have hMark (he : q.1 = A.time) : (F.toFun q).1 = B.time := by
    have hEq : (A.time,q.2) = q := Prod.ext he.symm rfl
    have hx := (interior_subset (F.source_domain.inside hq)).2 q.2
      (Or.inl (hEq.symm ▸ Relation.ReflTransGen.refl))
    exact hEq ▸ congrArg Prod.fst (F.onSlice q.2 hx)
  refine ⟨hq,hDates _ (F.maps hq),?_⟩
  rcases hqp.2 with ⟨hSideA,hReach⟩ | ⟨hSideA,hReach⟩
  · have hSideB : B.time ≤ (F.toFun q).1 :=
      (eq_or_lt_of_le hSideA).elim (fun he => (hMark he.symm).ge) (fun h => (hSide.1 h).le)
    refine Or.inl ⟨hSideB,P.maps_reaches hDates hFuture hReach ?_⟩
    intro z hqz hzp
    have hqzT := (reaches_of_speed_bound hSpeed hqz).1
    have hzpT := (reaches_of_speed_bound hSpeed hzp).1
    exact F.source_domain.towardsSlice p hp z (hI.out hqp.1 hpT ⟨hqzT,hzpT⟩)
      (Or.inl ⟨hSideA.trans hqzT,hzp⟩)
  · have hSideB : (F.toFun q).1 ≤ B.time :=
      (eq_or_lt_of_le hSideA).elim (fun he => (hMark he).le) (fun h => (hSide.2 h).le)
    refine Or.inr ⟨hSideB,P.maps_reaches hDates hFuture hReach ?_⟩
    intro z hpz hzq
    have hpzT := (reaches_of_speed_bound hSpeed hpz).1
    have hzqT := (reaches_of_speed_bound hSpeed hzq).1
    exact F.source_domain.towardsSlice p hp z (hI.out hpT hqp.1 ⟨hpzT,hzqT⟩)
      (Or.inr ⟨hzqT.trans hSideA,hpz⟩)

private theorem exists_marked_predecessor_near {c : Constants} {A : Wait}
    (h : MarkedCausalControl (c := c) A) {q p : Four}
    (hqT : q.1 ∈ A.times) (hpT : p.1 ∈ A.times) (hqMark : q.1 ≠ A.time)
    (hqp : (q,p) ∈ closure (towardsMarkedSliceGraph A)) {N : Set Four} (hN : N ∈ 𝓝 q)
    {x : ℕ → Four} (hx : Tendsto x atTop (𝓝 p)) :
    ∃ r ∈ N, ∀ᶠ n in atTop, (r,x n) ∈ towardsMarkedSliceGraph A := by
  have hqDate := (towards_marked_slice_closed_speed h.speed_nonneg h.speed_bound hqp).1
  have hTend : Tendsto (fun t : ℝ => (t,q.2)) (𝓝 q.1) (𝓝 q) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hIn := (hTend.eventually hN).and (h.solved.times_open.mem_nhds hqT)
  rcases lt_or_gt_of_ne hqMark with hBelow | hAbove
  · have hpBelow : p.1 < A.time := by
      by_contra! hn
      rw [uIcc_of_le hn] at hqDate
      exact hBelow.not_ge hqDate.1
    have hNear := hIn.and (isOpen_Iio.mem_nhds hBelow)
    obtain ⟨t,⟨⟨htN,htT⟩,htSide⟩,htDate⟩ := ((eventually_nhdsWithin_of_eventually_nhds hNear :
      ∀ᶠ t : ℝ in 𝓝[>] q.1, ((t,q.2) ∈ N ∧ t ∈ A.times) ∧ t < A.time).and
      self_mem_nhdsWithin).exists
    have hC := (marked_predecessor_closed_future h.speed_bound hqp).2 hpBelow
    have hR := eventually_reaches_of_closed_future_clock h.solved h.connected h.speed_nonneg h.speed_le
      h.margin_pos h.speed_bound h.vertical h.mixed hpT hqT hC hpT htT (Or.inl ⟨rfl,htDate⟩)
    exact ⟨(t,q.2),htN,((hx.prodMk_nhds tendsto_const_nhds).eventually hR).mono
      (fun _ hn => ⟨htT,Or.inr ⟨htSide.le,hn⟩⟩)⟩
  · have hpAbove : A.time < p.1 := by
      by_contra! hn
      rw [uIcc_of_ge hn] at hqDate
      exact hAbove.not_ge hqDate.2
    have hNear := hIn.and (isOpen_Ioi.mem_nhds hAbove)
    obtain ⟨t,⟨⟨htN,htT⟩,htSide⟩,htDate⟩ := ((eventually_nhdsWithin_of_eventually_nhds hNear :
      ∀ᶠ t : ℝ in 𝓝[<] q.1, ((t,q.2) ∈ N ∧ t ∈ A.times) ∧ A.time < t).and
      self_mem_nhdsWithin).exists
    have hC := (marked_predecessor_closed_future h.speed_bound hqp).1 hpAbove
    have hR := eventually_reaches_of_closed_future_clock h.solved h.connected h.speed_nonneg h.speed_le
      h.margin_pos h.speed_bound h.vertical h.mixed hqT hpT hC htT hpT (Or.inr ⟨htDate,rfl⟩)
    exact ⟨(t,q.2),htN,((tendsto_const_nhds.prodMk_nhds hx).eventually hR).mono
      (fun _ hn => ⟨htT,Or.inl ⟨htSide.le,hn⟩⟩)⟩

private theorem exists_marked_predecessor_subseq {B : Wait} {C : ℝ}
    (hC : 0 ≤ C) (hSpeed : CausalSpeedBound B C) {x y : ℕ → Four} {p : Four}
    (hy : Tendsto y atTop (𝓝 p)) (hxy : ∀ n, (x n,y n) ∈ towardsMarkedSliceGraph B) :
    ∃ (q : Four) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 q) ∧
      (q,p) ∈ closure (towardsMarkedSliceGraph B) := by
  let K : Set Four := Icc (min B.time (p.1-1)) (max B.time (p.1+1)) ×ˢ
    closedBall p.2 (C * (|p.1-B.time|+1)+1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hDate : ∀ᶠ n in atTop, (y n).1 ∈ Ioo (p.1-1) (p.1+1) :=
    hy.fst_nhds.eventually (isOpen_Ioo.mem_nhds ⟨sub_lt_self _ zero_lt_one,lt_add_one _⟩)
  have hSpace := hy.snd_nhds.eventually (ball_mem_nhds p.2 zero_lt_one)
  have hx : ∀ᶠ n in atTop, x n ∈ K := by
    filter_upwards [hDate,hSpace] with n hnT hnX
    obtain ⟨hxT,hxX⟩ := towards_marked_slice_closed_speed hC hSpeed (subset_closure (hxy n))
    have hAbs : |(y n).1-p.1| < 1 := abs_lt.mpr
      ⟨by linarith only [hnT.1],by linarith only [hnT.2]⟩
    have hDatePrice : |(y n).1-B.time| ≤ |p.1-B.time|+1 :=
      (abs_sub_le _ p.1 _).trans (by linarith only [hAbs])
    refine ⟨⟨(min_le_min_left _ hnT.1.le).trans hxT.1,
      hxT.2.trans (max_le_max_left _ hnT.2.le)⟩,?_⟩
    exact (dist_triangle _ (y n).2 _).trans
      (add_le_add (hxX.trans (mul_le_mul_of_nonneg_left hDatePrice hC)) hnX.le)
  obtain ⟨q,_,φ,hφ,hLim⟩ := hK.tendsto_subseq' hx.frequently
  exact ⟨q,φ,hφ,hLim,mem_closure_of_tendsto (hLim.prodMk_nhds (hy.comp hφ.tendsto_atTop))
    (Eventually.of_forall (fun n => hxy (φ n)))⟩

/-- Transport one exterior predecessor by pushing toward the mark, then
extracting a compact subsequence of its images. -/
theorem Identification.exists_paired_exterior_predecessor {c : Constants} {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} (F : Identification A B σ)
    (hA : MarkedCausalControl (c := c) A) {CB : ℝ} (hCB : 0 ≤ CB) (hB : CausalSpeedBound B CB)
    (hFuture : ∀ p ∈ F.source, ∀ w : Four, 0 ≤ w.1 → metricPair (A.metric p) w w ≤ 0 →
      0 ≤ (fderiv ℝ F.toFun p w).1)
    {u v q : Four} (hPair : (u,v) ∈ pairedExterior F) (hu : u ∈ A.domain O)
    (hq : q ∉ F.source) (hqu : (q,u) ∈ closure (towardsMarkedSliceGraph A)) :
    ∃ q', (q,q') ∈ pairedExterior F ∧ PairedPrecedes A B (q,q') (u,v) := by
  obtain ⟨_,_,x,hx,hLim,hImg⟩ := (mem_pairedExterior_iff (F := F)).mp hPair
  have hqDom := hA.predecessor_mem_domain F.source_domain hu hqu
  have hqNe : q.1 ≠ A.time := fun he => hq (IsSubdevelopment.mem_of_domain_of_marked_date F.source_domain hqDom he)
  let D : Set (Four × Four) := {z | z.1 ∈ F.source ∧
    (F.toFun z.1,z.2) ∈ towardsMarkedSliceGraph B}
  have hClose : (q,v) ∈ closure D := by
    rw [mem_closure_iff_nhds]
    intro W hW
    obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hW
    obtain ⟨r,hr,hTail⟩ := exists_marked_predecessor_near hA (interior_subset hqDom).1
      (interior_subset hu).1 hqNe hqu hU hLim
    obtain ⟨n,hn,hNV⟩ := (hTail.and (hImg.eventually hV)).exists
    have hRes := Identification.maps_marked_reaches F hA.connected hA.speed_bound hA.vertical hFuture (hx n) hn
    exact ⟨(r,F.toFun (x n)),hUV ⟨hr,hNV⟩,hRes⟩
  obtain ⟨z,hz,hzLim⟩ := mem_closure_iff_seq_limit.mp hClose
  obtain ⟨q',φ,hφ,hLim',hPred⟩ := exists_marked_predecessor_subseq hCB hB hzLim.snd_nhds
    (fun n => (hz n).2)
  have hFirst : Tendsto (fun n => (z (φ n)).1) atTop (𝓝 q) :=
    hzLim.fst_nhds.comp hφ.tendsto_atTop
  have hSource (n : ℕ) : (z (φ n)).1 ∈ F.source := (hz (φ n)).1
  have hOut : q' ∉ F.target := fun he => hq (pairedLimit_of_mem_target F hSource hFirst hLim' he).1
  exact ⟨q',(mem_pairedExterior_iff (F := F)).mpr ⟨hq,hOut,_,hSource,hFirst,hLim'⟩,hqu,hPred⟩

/-- A paired exterior limit for a comparison is a paired exterior limit for
its inverse after switching the two coordinates. -/
theorem mem_pairedExterior_reverse {A B : Wait} {O O' : Set Space3}
    {σ : SliceIdentification O O'} (F : Identification A B σ) {u v : Four}
    (h : (u,v) ∈ pairedExterior F) : (v,u) ∈ pairedExterior (reverseIdentification F) := by
  obtain ⟨hu,hv,x,hx,hLim,hImg⟩ := (mem_pairedExterior_iff (F := F)).mp h
  refine (mem_pairedExterior_iff (F := reverseIdentification F)).mpr
    ⟨hv,hu,F.toFun ∘ x,fun n => F.maps (hx n),hImg,?_⟩
  exact hLim.congr (fun n => (F.leftInv (hx n)).symm)

/-- Compact marked intervals give two-sided exterior predecessor transport. -/
theorem Identification.pairedExteriorPredecessorTransport {c : Constants} {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} (F : Identification A B σ)
    (hA : MarkedCausalControl (c := c) A) (hB : MarkedCausalControl (c := c) B)
    (hFutureA : ∀ p ∈ F.source, ∀ w : Four, 0 ≤ w.1 → metricPair (A.metric p) w w ≤ 0 →
      0 ≤ (fderiv ℝ F.toFun p w).1)
    (hFutureB : ∀ p ∈ F.target, ∀ w : Four, 0 ≤ w.1 → metricPair (B.metric p) w w ≤ 0 →
      0 ≤ (fderiv ℝ F.invFun p w).1) : PairedExteriorPredecessorTransport F := by
  rintro ⟨u,v⟩ hPair hu hv
  constructor
  · exact fun _ hq hqu => Identification.exists_paired_exterior_predecessor F hA
      hB.speed_nonneg hB.speed_bound hFutureA hPair hu hq hqu
  · intro q' hq' hqv
    obtain ⟨q,hq,hPred⟩ := Identification.exists_paired_exterior_predecessor
      (reverseIdentification F) hB hA.speed_nonneg hA.speed_bound hFutureB
      (mem_pairedExterior_reverse F hPair) hv hq' hqv
    obtain ⟨hq',hq,x,hx,hLim,hImg⟩ := (mem_pairedExterior_iff (F := reverseIdentification F)).mp hq
    have hA' : Tendsto (F.toFun ∘ (F.invFun ∘ x)) atTop (𝓝 q') :=
      hLim.congr (fun n => (F.rightInv (hx n)).symm)
    exact ⟨q,(mem_pairedExterior_iff (F := F)).mpr
      ⟨hq,hq',F.invFun ∘ x,fun n => F.invMaps (hx n),hImg,hA'⟩,hPred.2,hPred.1⟩

/-- Within the two original open domains, a paired exterior boundary limit
has simultaneous extrema toward each marked slice. -/
theorem Identification.exists_paired_exterior_extrema_of_control {c : Constants} {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} (F : Identification A B σ)
    (hA : MarkedCausalControl (c := c) A) (hB : MarkedCausalControl (c := c) B)
    (hFutureA : ∀ p ∈ F.source, ∀ w : Four, 0 ≤ w.1 → metricPair (A.metric p) w w ≤ 0 →
      0 ≤ (fderiv ℝ F.toFun p w).1)
    (hFutureB : ∀ p ∈ F.target, ∀ w : Four, 0 ≤ w.1 → metricPair (B.metric p) w w ≤ 0 →
      0 ≤ (fderiv ℝ F.invFun p w).1)
    {p : Four × Four} (hp : p ∈ pairedExterior F) (hpA : p.1 ∈ A.domain O) (hpB : p.2 ∈ B.domain O') :
    ∃ z ∈ pairedExterior F, z.1 ∈ A.domain O ∧ z.2 ∈ B.domain O' ∧
      (∀ q ∉ F.source, (q,z.1) ∈ closure (towardsMarkedSliceGraph A) → q = z.1) ∧
      (∀ q ∉ F.target, (q,z.2) ∈ closure (towardsMarkedSliceGraph B) → q = z.2) := by
  refine exists_paired_exterior_extrema F hA.speed_nonneg hB.speed_nonneg hA.speed_bound hB.speed_bound
    (hA.predecessor_mem_domain F.source_domain) (hB.predecessor_mem_domain F.target_domain) ?_
    (Identification.pairedExteriorPredecessorTransport F hA hB hFutureA hFutureB) hp hpA hpB
  intro r q p hu hv hrq hqp
  exact ⟨hA.predecessor_trans (interior_subset hu).1 hrq.1 hqp.1,
    hB.predecessor_trans (interior_subset hv).1 hrq.2 hqp.2⟩

end QG.Scalar.Geometry
