import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterTiltedOrder
import QG.Scalar.Measurements.Stations.Optics.SourceConeClock

/-! Causal clock ordering extends to limits of causal pairs on the signed leaves. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
  {D : QG.Canonical.Null.Diamond e b z}

private theorem seedMaster_laterEndpoint
    (h : StationConeControl D) {p q : Four} {t : ℝ}
    (hp : p.1 ∈ D.slab) (hq : q.1 ∈ D.slab) (ht : t ∈ D.slab) (hlt : q.1 < t)
    (hClosed : (p,q) ∈ closure (futureReachGraph (stationConeWait D))) :
    ∀ᶠ w in 𝓝 p, Reaches D.g D.slab w (t,q.2) := by
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp
    (eventually_reaches_of_closed_future_clock h.solved h.interval
      (by norm_num : (0 : ℝ) ≤ 9) le_rfl (by norm_num : (0 : ℝ) < 1/4)
      h.speed h.vertical h.mixed hp hq hClosed hp ht (Or.inl ⟨rfl,hlt⟩))
  exact mem_of_superset hU fun w hw =>
    hUV (show (w,(t,q.2)) ∈ U ×ˢ V from ⟨hw,mem_of_mem_nhds hV⟩)

private theorem seedMaster_closedPredecessor_of_vertexBefore
    (h : StationConeControl D) {p q : Four} {a b : ℝ}
    (hp : p.1 ∈ D.slab) (hq : q.1 ∈ D.slab)
    (ha : a ∈ D.slab) (hb : b ∈ D.slab) (hab : a < b)
    (hClosed : (p,q) ∈ closure (futureReachGraph (stationConeWait D)))
    (hReach : Reaches D.g D.slab q (a,0)) :
    p ∈ interior {w | Reaches D.g D.slab w (b,0)} := by
  have hNearQ : ∀ᶠ w in 𝓝 q, Reaches D.g D.slab w (b,0) :=
    seedMaster_laterEndpoint h hq ha hb hab (subset_closure hReach)
  let line (s : ℝ) : Four := (s,q.2)
  have hLine : Continuous line := continuous_id.prodMk continuous_const
  have hNearDate : ∀ᶠ s in 𝓝 q.1, s ∈ D.slab ∧ Reaches D.g D.slab (s,q.2) (b,0) :=
    (show ∀ᶠ s in 𝓝 q.1, s ∈ D.slab from D.regular.1.mem_nhds hq).and
      (hLine.continuousAt.preimage_mem_nhds hNearQ)
  obtain ⟨s,hs,hLater⟩ := ((hNearDate.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] q.1, s ∈ Ioi q.1)).exists
  apply mem_interior_iff_mem_nhds.mpr
  exact (seedMaster_laterEndpoint h hp hq hs.1 hLater hClosed).mono
    fun _ hw => hw.trans hs.2

/-- On a common signed strip, the incoming label is nonincreasing even
for limiting causal pairs of positive spheres. -/
theorem SeedDiamondRawInputs.seedMaster_closedTiltedOrder
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationConeControl D →
      ∃ δ > 0, Ioo (-δ) δ ⊆ P.U ∧
        ∀ p ∈ Ioo (-δ) δ ×ˢ Ioc 0 P.rim, ∀ q ∈ Ioo (-δ) δ ×ˢ Ioc 0 P.rim,
          ∀ n m : Space3, ‖n‖ = 1 → ‖m‖ = 1 →
            (radialMap P.q p n, radialMap P.q q m) ∈
              closure (futureReachGraph (stationConeWait D)) → q.1 ≤ p.1 := by
  intro D h
  obtain ⟨δ,hδ,hStrip,hAnti⟩ := P.seedMaster_tiltedAxis
  have hZero : (0 : ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
  let f (u : ℝ) := (P.q (u,0)).1
  refine ⟨δ,hδ,hStrip,?_⟩
  intro p hp q hq n m hn hm hClosed
  by_contra! hlt
  let X := radialMap P.q p n
  let Y := radialMap P.q q m
  have hX : X.1 ∈ D.slab := P.date p ⟨hStrip hp.1, P.arc (Ioc_subset_Icc_self hp.2)⟩
  have hY : Y.1 ∈ D.slab := P.date q ⟨hStrip hq.1, P.arc (Ioc_subset_Icc_self hq.2)⟩
  have hP : f p.1 ∈ D.slab := P.date (p.1,0) ⟨hStrip hp.1,hZero⟩
  have hQ : f q.1 ∈ D.slab := P.date (q.1,0) ⟨hStrip hq.1,hZero⟩
  have hYTip : Reaches D.g D.slab Y (f q.1,0) := by
    rcases q with ⟨u,r⟩
    exact (P.seedMaster_leafNullBoundary hχ hz (hStrip hq.1) hq.2 hm).1
  have hFront : X ∈ frontier {w | Reaches D.g D.slab w (f p.1,0)} := by
    rcases p with ⟨u,r⟩
    exact (P.seedMaster_leafNullBoundary hχ hz (hStrip hp.1) hp.2 hn).2.2
  have hInt := seedMaster_closedPredecessor_of_vertexBefore h hX hY hQ hP
    (hAnti hp.1 hq.1 hlt) hClosed hYTip
  exact Set.disjoint_left.mp disjoint_interior_frontier hInt hFront

end QG.Scalar.Laboratory
