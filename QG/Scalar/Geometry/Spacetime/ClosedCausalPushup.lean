import QG.Scalar.Geometry.Spacetime.BoundaryAttachment
import QG.Scalar.Geometry.Spacetime.BoundaryVerticalAccess

/-! Endpoint push-up for pieces supplies composition in the closed causal
relation toward the marked slice. -/

noncomputable section
open Filter Set Metric
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields

private theorem reaches_endpoint_stability_of_piece {c : Constants} {A : Wait} (hS : SolvedWait c A)
    (hI : OrdConnected A.times)
    (hVert : ∀ p : Four, p.1 ∈ A.times → metricPair (A.metric p) (1,0) (1,0) < 0)
    (hPush : ∀ {p q : Four}, causalPiece A.metric A.times p q →
      ∀ W ∈ 𝓝 q, ∃ q' ∈ W, ∀ᶠ p' in 𝓝 p, causalPiece A.metric A.times p' q')
    {p q : Four} (hp : p.1 ∈ A.times) (hr : Reaches A.metric A.times p q) :
    ∀ W ∈ 𝓝 q, ∃ q' ∈ W, ∀ᶠ p' in 𝓝 p, Reaches A.metric A.times p' q' := by
  induction hr with
  | refl =>
    intro W hW
    have hVertPoint : Tendsto (fun t : ℝ => (t,p.2)) (𝓝[>] p.1) (𝓝 p) :=
      (tendsto_id.prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    have ht := (hVertPoint.eventually hW).and
      (((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (hS.times_open.mem_nhds hp)).and
        (show ∀ᶠ t in 𝓝[>] p.1, p.1 < t from self_mem_nhdsWithin))
    obtain ⟨t,htW,htI,hpt⟩ := ht.exists
    have hev := eventually_causalPiece_of_vertical_timelike hS hI hVert hp htI hpt p.2
    have hpair : Tendsto (fun x : Four => (x,(t,p.2))) (𝓝 p) (𝓝 (p,(t,p.2))) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact ⟨(t,p.2),htW,(hpair.eventually hev).mono fun _ h => Relation.ReflTransGen.single h⟩
  | @tail r q _ hEdge ih =>
    intro W hW
    obtain ⟨q',hq'W,hq'⟩ := hPush hEdge W hW
    obtain ⟨r',hr',hReach⟩ := ih _ hq'
    exact ⟨q',hq'W,hReach.mono fun _ hp' => hp'.tail hr'⟩

private theorem reaches_initial_stability_of_piece {c : Constants} {A : Wait} (hS : SolvedWait c A)
    (hI : OrdConnected A.times)
    (hVert : ∀ p : Four, p.1 ∈ A.times → metricPair (A.metric p) (1,0) (1,0) < 0)
    (hPush : ∀ {p q : Four}, causalPiece A.metric A.times p q →
      ∀ W ∈ 𝓝 p, ∃ p' ∈ W, ∀ᶠ q' in 𝓝 q, causalPiece A.metric A.times p' q')
    {p q : Four} (hq : q.1 ∈ A.times) (hr : Reaches A.metric A.times p q) :
    ∀ W ∈ 𝓝 p, ∃ p' ∈ W, ∀ᶠ q' in 𝓝 q, Reaches A.metric A.times p' q' := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro W hW
    have hVertPoint : Tendsto (fun t : ℝ => (t,q.2)) (𝓝[<] q.1) (𝓝 q) :=
      (tendsto_id.prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    have ht := (hVertPoint.eventually hW).and
      (((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (hS.times_open.mem_nhds hq)).and
        (show ∀ᶠ t in 𝓝[<] q.1, t < q.1 from self_mem_nhdsWithin))
    obtain ⟨t,htW,htI,htq⟩ := ht.exists
    have hev := eventually_causalPiece_of_vertical_timelike hS hI hVert htI hq htq q.2
    have hpair : Tendsto (fun x : Four => ((t,q.2),x)) (𝓝 q) (𝓝 ((t,q.2),q)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact ⟨(t,q.2),htW,(hpair.eventually hev).mono fun _ h => Relation.ReflTransGen.single h⟩
  | @head p r hEdge _ ih =>
    intro W hW
    obtain ⟨p',hp'W,hp'⟩ := hPush hEdge W hW
    obtain ⟨r',hr',hReach⟩ := ih _ hp'
    exact ⟨p',hp'W,hReach.mono fun _ hq' => hq'.head hr'⟩

/-- To compose a limiting causal segment with an actual segment, it is enough
to be able to move the endpoint of each causal piece a little outward and
then perturb its other endpoint. The same statement works toward either side
of the original marked slice. -/
theorem closedCausalComposition_of_piece_pushup {c : Constants} {A : Wait} (hS : SolvedWait c A)
    (hI : OrdConnected A.times) {C : ℝ} (hC : 0 ≤ C) (hSpeed : CausalSpeedBound A C)
    (hVert : ∀ p : Four, p.1 ∈ A.times → metricPair (A.metric p) (1,0) (1,0) < 0)
    (hPushFuture : ∀ {p q : Four}, causalPiece A.metric A.times p q →
      ∀ W ∈ 𝓝 q, ∃ q' ∈ W, ∀ᶠ p' in 𝓝 p, causalPiece A.metric A.times p' q')
    (hPushPast : ∀ {p q : Four}, causalPiece A.metric A.times p q →
      ∀ W ∈ 𝓝 p, ∃ p' ∈ W, ∀ᶠ q' in 𝓝 q, causalPiece A.metric A.times p' q') :
    ClosedCausalComposition A := by
  intro r q p hrq hqp
  by_cases hq : q.1 = A.time
  · obtain ⟨hrT,hrDist⟩ := towards_marked_slice_closed_speed hC hSpeed hrq
    have hrqT : r.1 = q.1 := by simpa only [hq,uIcc_self,mem_singleton_iff] using hrT
    have hrqS : r.2 = q.2 := by
      apply dist_le_zero.mp
      simpa only [hq,sub_self,abs_zero,mul_zero] using hrDist
    rw [Prod.ext hrqT hrqS]
    exact subset_closure hqp
  · apply mem_closure_iff_nhds.mpr
    intro W hW
    obtain ⟨Wr,hr,Wp,hp,hWsub⟩ := mem_nhds_prod_iff.mp hW
    obtain ⟨hqA,hReach⟩ | ⟨hqA,hReach⟩ := hqp.2
    · have hqA' : A.time < q.1 := lt_of_le_of_ne hqA (Ne.symm hq)
      obtain ⟨p',hp',hpReach⟩ :=
        reaches_endpoint_stability_of_piece hS hI hVert hPushFuture hqp.1 hReach Wp hp
      have hSide : ∀ᶠ q' : Four in 𝓝 q, A.time < q'.1 :=
        continuous_fst.continuousAt.tendsto.eventually (p := fun x : ℝ => A.time < x) (isOpen_Ioi.mem_nhds hqA')
      obtain ⟨⟨r',q'⟩,hr'q',hr'q'D⟩ := mem_closure_iff_nhds.mp hrq _
        (mem_nhds_prod_iff.mpr ⟨Wr,hr,_,hpReach.and hSide,subset_rfl⟩)
      have hpair : Reaches A.metric A.times q' p' ∧ A.time < q'.1 := hr'q'.2
      refine ⟨(r',p'),hWsub ⟨hr'q'.1,hp'⟩,hr'q'D.1,?_⟩
      obtain ⟨hrA,hR⟩ | ⟨hrA,hR⟩ := hr'q'D.2
      · exact Or.inl ⟨hrA,hR.trans hpair.1⟩
      · exact (hpair.2.not_ge ((reaches_of_speed_bound hSpeed hR).1.trans hrA)).elim
    · have hqA' : q.1 < A.time := lt_of_le_of_ne hqA hq
      obtain ⟨p',hp',hpReach⟩ :=
        reaches_initial_stability_of_piece hS hI hVert hPushPast hqp.1 hReach Wp hp
      have hSide : ∀ᶠ q' : Four in 𝓝 q, q'.1 < A.time :=
        continuous_fst.continuousAt.tendsto.eventually (p := fun x : ℝ => x < A.time) (isOpen_Iio.mem_nhds hqA')
      obtain ⟨⟨r',q'⟩,hr'q',hr'q'D⟩ := mem_closure_iff_nhds.mp hrq _
        (mem_nhds_prod_iff.mpr ⟨Wr,hr,_,hpReach.and hSide,subset_rfl⟩)
      have hpair : Reaches A.metric A.times p' q' ∧ q'.1 < A.time := hr'q'.2
      refine ⟨(r',p'),hWsub ⟨hr'q'.1,hp'⟩,hr'q'D.1,?_⟩
      obtain ⟨hrA,hR⟩ | ⟨hrA,hR⟩ := hr'q'D.2
      · exact (hpair.2.not_ge (hrA.trans (reaches_of_speed_bound hSpeed hR).1)).elim
      · exact Or.inr ⟨hrA,hpair.1.trans hR⟩

end QG.Scalar.Geometry
