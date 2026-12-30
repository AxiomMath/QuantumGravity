import QG.Scalar.Geometry.Spacetime.ComparisonWaitCausalComposition
import QG.Scalar.Geometry.Spacetime.ClosedCausalPushupUniform
import QG.Scalar.Measurements.Survey.Apparatus.StationPriorGeometry
import QG.Canonical.CarrierLabels

/-! Closed causal push-up on the singleton, restricted to the two-tip
slab itself. The cutoff in the size of the initial data is uniform
in the positions of both tips and in the compact source. -/

noncomputable section
open Filter Set QG.ScalarModel
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.CommonDevelopment Canonical.Null QG.Scalar.Geometry Fields

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {b τ : ℝ} {D : Diamond e b z}

/-- The original singleton, with its actual equatorial data. -/
def stationConeWait (D : Diamond e b z) : Wait where
  metric := D.g
  scalar := D.field
  times := D.slab
  time := 0
  time_mem := D.regular.2.1 ⟨D.regular.2.2.1.le,D.regular.2.2.2.1.le⟩
  cauchy := let y := Canonical.segment e [(z,0)] 0 0
            cauchyData c (e.lift y) y

structure StationConeControl (D : Diamond e b z) : Prop where
  solved : SolvedWait c (stationConeWait D)
  interval : OrdConnected D.slab
  speed : CausalSpeedBound (stationConeWait D) 9
  vertical : ∀ p : Four, p.1 ∈ D.slab → metricPair (D.g p) (1,0) (1,0) < 0
  mixed : VerticalConeMargin (stationConeWait D) 9 (1/4)

/-- Restrict the solved comparison wait before applying push-up.
Every curve in the conclusion therefore stays in the prescribed slab. -/
theorem stationConeControl_small (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift) (ht : e.time ≤ G.time)
    (hτ : 0 < τ) :
    ∃ δ ∈ Ioc 0 e.small, τ ≤ e.time / δ ∧
      ∀ {z : Label} {b : ℝ} (D : Diamond e b z), D.slab = Ioo (-τ) τ →
        xNorm 6 (energyData c z) < δ → StationConeControl D := by
  obtain ⟨d,hd,_,h⟩ := G.comparisonWait_causal_control
  let δ := min d (min e.small (e.time / τ))
  have hδ : δ ∈ Ioc 0 e.small :=
    ⟨lt_min hd (lt_min e.positive.2.1 (div_pos e.positive.2.2.1 hτ)),
      (min_le_right ..).trans (min_le_left ..)⟩
  have htime : τ ≤ e.time/δ := by
    rw [le_div_iff₀ hδ.1,mul_comm]
    exact (le_div_iff₀ hτ).mp ((min_le_right ..).trans (min_le_right ..))
  refine ⟨δ,hδ,htime,?_⟩
  intro z b D hSlab hsize
  let y := Canonical.restart e [(z,0)] 0
  have hy : y = energyData c z := by simp [y,Canonical.restart,Canonical.follow]
  have hs : SmoothEnergy y := hy.symm ▸ Canonical.CarrierLabels.smoothLabels c z
  have hsz : xNorm 6 y ≤ δ := hy.symm ▸ hsize.le
  have hsub : D.slab ⊆ Canonical.comparisonTimes e δ := by
    rw [hSlab]
    exact Ioo_subset_Ioo (neg_le_neg htime) htime
  have h₀ : (0 : ℝ) ∈ Canonical.comparisonTimes e δ := hsub (stationConeWait D).time_mem
  obtain ⟨hspeed,hvert,_,hmix⟩ := h e hFlow hLift ht hs hsz hδ (min_le_left ..) h₀
  have hsol := comparisonWait_solved e hs hsz hδ h₀
  have hprod := prod_mono hsub (Subset.rfl : (univ : Set Space3) ⊆ univ)
  refine ⟨⟨D.regular.1,fun i j => (hsol.metric_smooth i j).mono hprod,
    hsol.scalar_smooth.mono hprod,fun p hp => hsol.equations p (hsub hp),
    fun p hp => hsol.margins p (hsub hp)⟩,?_,fun p hp => hspeed p (hsub hp),
    fun p hp => hvert p (hsub hp),fun p hp => hmix p (hsub hp)⟩
  rw [hSlab]
  exact ordConnected_Ioo

theorem StationConeControl.vert (h : StationConeControl D)
    {s t : ℝ} (hs : s ∈ D.slab) (ht : t ∈ D.slab) (hst : s ≤ t) (y : Space3) :
    Reaches D.g D.slab (s,y) (t,y) :=
  vertical_reaches (A := stationConeWait D) h.interval
    (fun p hp => (h.vertical p hp).le) hs ht hst y

theorem StationConeControl.earlier (h : StationConeControl D)
    {p q : Four} (hp : p.1 ∈ D.slab) (hpq : Reaches D.g D.slab p q)
    {s : ℝ} (hs : s ∈ D.slab) (hlt : s < p.1) :
    (s,p.2) ∈ interior {r | Reaches D.g D.slab r q} := by
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp
    (eventually_causalPiece_of_vertical_timelike h.solved h.interval h.vertical hs hp hlt p.2)
  apply mem_interior_iff_mem_nhds.mpr
  exact mem_of_superset hU fun r hr =>
    hpq.head (hsub (show (r,p) ∈ U ×ˢ V from ⟨hr,mem_of_mem_nhds hV⟩))

/-- A limiting predecessor of an interior point still has an open
margin to the future tip. -/
theorem StationConeControl.predecessor (h : StationConeControl D) {p q : Four}
    (hp : p.1 ∈ D.slab) (hq : q ∈ D.domain)
    (hcl : (p,q) ∈ closure (futureReachGraph (stationConeWait D))) :
    p ∈ interior {r | Reaches D.g D.slab r (D.future,0)} := by
  have hdate := D.regular.2.1 (QG.Scalar.Laboratory.stationPrior_domain_dates D (subset_closure hq))
  have ho : IsOpen D.domain := by rw [D.diamond]; exact isOpen_interior
  let f : ℝ → Four := fun t => (t,q.2)
  have hf : Continuous f := continuous_id.prodMk continuous_const
  have hnear : ∀ᶠ t in 𝓝 q.1, f t ∈ D.domain := hf.continuousAt.preimage_mem_nhds (ho.mem_nhds hq)
  obtain ⟨t,ht,hqt⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] q.1, t ∈ Ioi q.1)).exists
  have ht' := D.regular.2.1 (QG.Scalar.Laboratory.stationPrior_domain_dates D (subset_closure ht))
  rw [D.diamond] at ht
  have hend : Reaches D.g D.slab (t,q.2) (D.future,0) := (interior_subset ht).2
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp
    (eventually_reaches_of_closed_future_clock h.solved h.interval
      (by norm_num : (0:ℝ) ≤ 9) le_rfl (by norm_num : (0:ℝ) < 1/4)
      h.speed h.vertical h.mixed hp hdate hcl hp ht' (Or.inl ⟨rfl,hqt⟩))
  apply mem_interior_iff_mem_nhds.mpr
  exact mem_of_superset hU fun r hr =>
    (show Reaches D.g D.slab r (t,q.2) from
      hsub (show (r,(t,q.2)) ∈ U ×ˢ V from ⟨hr,mem_of_mem_nhds hV⟩)).trans hend

end QG.Scalar.Measurements.Stations
