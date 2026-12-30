import QG.Scalar.Measurements.Area.Traces.Endpoint
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedScreenTransport
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingMatchedVertexFrame

/-! Affine rays and the full parallel screen as one autonomous system. -/

noncomputable section
open Filter Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Area.Sky

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory Fields Geometry.Gauge
open private parallelConnection parallelConnection_apply
  from QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedScreenTransport
open private affineVacuum affineVacuum_hasDerivAt from QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedAffineSlab

/-- Smooth nondegenerate spacetime domain containing the entire signed
zero-amplitude slice. Its width in amplitude may depend on the date. -/
structure MetricDomain (g : ℝ → Metric4) (V : Set (ℝ × Four)) : Prop where
  flat : g 0 = fun _ => assemble 1 1 0
  domain : IsOpen V
  zero : ∀ q, (0,q) ∈ V
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × Four => g p.1 p.2 i j) V
  symm : ∀ p ∈ V, (g p.1 p.2).IsSymm
  det : ∀ p ∈ V, (g p.1 p.2).det ≠ 0

abbrev Frame := ℝ → Four →L[ℝ] Four
abbrev ScreenMap := Space3 →L[ℝ] Four
abbrev RayState := ((ℝ × Four) × Four) × ScreenMap

def spray (g : ℝ → Metric4) (z : RayState) : RayState :=
  (signedGeodesicSpray g z.1,
    -((parallelConnection (g z.1.1.1) z.1.1.2 z.1.2).comp z.2))

def launch (tip : Four) (E : Frame) (a : ℝ) (n : Space3) : RayState :=
  (((a,tip),E a (-1,n)),(E a).comp (ContinuousLinearMap.inr ℝ ℝ Space3))

def flight (g : ℝ → Metric4) (tip : Four) (E : Frame) (a : ℝ) (n : Space3) (t : ℝ) :
    RayState := endpoint (spray g) (launch tip E a n,t)

def stateDomain (V : Set (ℝ × Four)) : Set RayState := (V ×ˢ univ) ×ˢ univ

variable {g : ℝ → Metric4} {V : Set (ℝ × Four)} {tip : Four} {E : Frame}

theorem MetricDomain.spray_smooth (h : MetricDomain g V) :
    ContDiffOn ℝ ∞ (spray g) (stateDomain V) := by
  apply contDiffOn_infty.mpr
  intro m
  have hg (i j : Index) := (h.smooth i j).of_le (show ((m+1 : ℕ) : ℕ∞ω) ≤ ∞ by simp)
  have hC : ContDiffOn ℝ m (fun z : RayState =>
      parallelConnection (g z.1.1.1) z.1.1.2 z.1.2) (stateDomain V) := by
    unfold parallelConnection
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ => ?_
    have hG := (signedMetricConnection_contDiffOn (n := m) (g := g) h.domain hg h.det i j k).comp
      (contDiff_fst.fst.contDiffOn (s := stateDomain V)) (fun _ hz => hz.1.1)
    have hw : ContDiffOn ℝ m (fun z : RayState => at4 z.1.2 j) (stateDomain V) := by
      simp_rw [← coordinate_apply]
      exact ((coordinate j).contDiff.comp contDiff_fst.snd).contDiffOn
    exact (hG.mul hw).smul contDiffOn_const
  exact ((signedGeodesicSpray_contDiffOn h.domain (n := m) (g := g) hg h.det).comp
    contDiff_fst.contDiffOn (fun _ hz => hz.1)).prodMk
    (hC.clm_comp contDiff_snd.contDiffOn).neg

structure Vertex (g : ℝ → Metric4) (tip : Four) (E : Frame) (r : ℝ) : Prop where
  radius : 0 < r
  id : E 0 = ContinuousLinearMap.id ℝ Four
  smooth : ContDiffOn ℝ ∞ E (Ioo (-r) r)
  time : ∀ a ∈ Ioo (-r) r, ∃ ν > (0:ℝ), E a (1,0) = ν • ((1:ℝ),(0:Space3))
  gram : ∀ a ∈ Ioo (-r) r, ∀ v w, metricPair (g a tip) (E a v) (E a w) = minkowski v w

theorem MetricDomain.vertex (h : MetricDomain g V) (tip : Four) :
    ∃ E r, Vertex g tip E r := by
  let O := (fun a : ℝ => (a,tip)) ⁻¹' V
  have hO : IsOpen O := h.domain.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨E,h0,r,hr,_,he,hi⟩ := matchedSky_vertex_frame (h := fun a => g a tip)
    hO (h.zero tip) (congrFun h.flat tip) (fun a ha => h.symm (a,tip) ha)
    (fun m i j => ((h.smooth i j).of_le (by simp)).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ h => h))
  exact ⟨E,r,hr,h0,contDiffOn_infty.mpr he,fun a ha => (hi a ha).1,fun a ha => (hi a ha).2⟩

variable {r : ℝ}

theorem Vertex.launch_smooth (h : Vertex g tip E r) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => launch tip E p.1 p.2) (Ioo (-r) r ×ˢ univ) := by
  have he := h.smooth.comp (contDiff_fst.contDiffOn (s := Ioo (-r) r ×ˢ (univ : Set Space3)))
    (fun _ hp => hp.1)
  exact (((contDiff_fst.prodMk contDiff_const).contDiffOn).prodMk
    (he.clm_apply (contDiff_const.prodMk contDiff_snd).contDiffOn)).prodMk
    (he.clm_comp contDiffOn_const)

private def straight (tip : Four) (n : Space3) (t : ℝ) : RayState :=
  (affineVacuum tip n t,ContinuousLinearMap.inr ℝ ℝ Space3)

private theorem straight_arc (h : MetricDomain g V) (e : Vertex g tip E r)
    (n : Space3) (t : ℝ) :
    Arc (spray g) (stateDomain V) (launch tip E 0 n,t) (straight tip n) := by
  refine ⟨?_, -(|t|+1), |t|+1, ⟨by linarith [abs_nonneg t], by positivity⟩,
    ⟨by linarith [neg_le_abs t], by linarith [le_abs_self t]⟩, ?_⟩
  · simp [straight,affineVacuum,launch,e.id]
  intro s _
  have hΓ (q w : Four) : parallelConnection (g 0) q w = 0 := by
    rw [h.flat]
    have hc (i j k : Index) : connection (fun _ => assemble 1 1 0) q i j k = 0 := by
      simp [connection,d4]
    apply ContinuousLinearMap.ext
    intro v
    rw [parallelConnection_apply,_root_.zero_apply]
    rw [← unit_expansion (connectionAlong (fun _ => assemble 1 1 0) q w v)]
    simp only [connectionAlong_entries,hc,zero_mul,Finset.sum_const_zero,zero_smul]
  have hsp : spray g (straight tip n s) = (signedGeodesicSpray g (affineVacuum tip n s),0) := by
    simp only [spray,straight,affineVacuum,hΓ,ContinuousLinearMap.zero_comp,neg_zero]
  refine ⟨⟨⟨h.zero _,mem_univ _⟩, mem_univ _⟩, ?_⟩
  rw [hsp]
  exact (affineVacuum_hasDerivAt tip n s g h.flat).prodMk
    (hasDerivAt_const s (ContinuousLinearMap.inr ℝ ℝ Space3 : ScreenMap))

theorem flight_vacuum (h : MetricDomain g V) (e : Vertex g tip E r)
    (n : Space3) (t : ℝ) :
    flight g tip E 0 n t =
      (((0,tip + t • ((-1,n) : Four)),(-1,n)), ContinuousLinearMap.inr ℝ ℝ Space3) :=
  (straight_arc h e n t).endpoint_eq ((h.domain.prod isOpen_univ).prod isOpen_univ)
    (h.spray_smooth.of_le (by simp))

set_option maxHeartbeats 700000 in
/-- A full open box around the compact vacuum launch. The same box
serves all derivatives. -/
theorem flight_box (h : MetricDomain g V) (e : Vertex g tip E r) {B : ℝ} (hB : 0 < B) :
    ∃ ε > (0 : ℝ), ∃ d > (0 : ℝ),
      Ioo (-ε) ε ⊆ Ioo (-r) r ∧
      ∀ a ∈ Ioo (-ε) ε, ∀ n ∈ closedBall (0 : Space3) 2, ∀ t ∈ Ioo (-d) (B+d),
        (launch tip E a n,t) ∈ reach (spray g) (stateDomain V) := by
  let φ (p : ℝ × Space3 × ℝ) := (launch tip E p.1 p.2.1,p.2.2)
  let D := Ioo (-r) r ×ˢ (univ : Set (Space3 × ℝ))
  let O := D ∩ φ ⁻¹' reach (spray g) (stateDomain V)
  have hc : ContinuousOn φ D :=
    (e.launch_smooth.continuousOn.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
      (fun _ hp => ⟨hp.1,mem_univ _⟩)).prodMk continuous_snd.snd.continuousOn
  have ho : IsOpen O := hc.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ)
    (reach_open ((h.domain.prod isOpen_univ).prod isOpen_univ) h.spray_smooth)
  let N := closedBall (0 : Space3) 2
  have hn : IsCompact N := isCompact_closedBall _ _
  have hk : ({0} : Set ℝ) ×ˢ (N ×ˢ Icc 0 B) ⊆ O := by
    rintro ⟨a,n,t⟩ ⟨ha,_,_⟩
    have h0 : a = 0 := ha
    subst a
    exact ⟨⟨⟨neg_lt_zero.mpr e.radius,e.radius⟩,mem_univ _⟩,⟨_,straight_arc h e n t⟩⟩
  obtain ⟨A,P,hA,hP,h0,hk',hsub⟩ :=
    generalized_tube_lemma isCompact_singleton (hn.prod isCompact_Icc) ho hk
  obtain ⟨_,J,_,hJ,hN,hI,hNJ⟩ := generalized_tube_lemma hn isCompact_Icc hP hk'
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp (hA.mem_nhds (h0 (mem_singleton _)))
  obtain ⟨d,hd,hd'⟩ := isCompact_Icc.exists_cthickening_subset_open hJ hI
  have ht : Ioo (-d) (B+d) ⊆ J := by
    intro t ht
    apply hd'
    by_cases hlow : t < 0
    · apply mem_cthickening_of_dist_le _ _ d _ (left_mem_Icc.mpr hB.le)
      rw [Real.dist_eq, sub_zero, abs_of_neg hlow]
      linarith [ht.1]
    by_cases hhigh : B < t
    · apply mem_cthickening_of_dist_le _ _ d _ (right_mem_Icc.mpr hB.le)
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hhigh)]
      linarith [ht.2]
    exact self_subset_cthickening _ ⟨le_of_not_gt hlow, le_of_not_gt hhigh⟩
  have ha : Ioo (-ε) ε ⊆ A := by
    rw [Real.ball_eq_Ioo,zero_sub,zero_add] at hε'
    exact hε'
  have hz : (0 : Space3) ∈ N := Metric.mem_closedBall_self (by norm_num)
  exact ⟨ε,hε,d,hd,fun a hx =>
    (hsub (a := (a,0,0)) ⟨ha hx, hNJ (a := (0,0)) ⟨hN hz,hI (left_mem_Icc.mpr hB.le)⟩⟩).1.1,
    fun a h₁ n h₂ t h₃ => (hsub (a := (a,n,t)) ⟨ha h₁,hNJ (a := (n,t)) ⟨hN h₂,ht h₃⟩⟩).2⟩

end QG.Scalar.Measurements.Area.Sky
