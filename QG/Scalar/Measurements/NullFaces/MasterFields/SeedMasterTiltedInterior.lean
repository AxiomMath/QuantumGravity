import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterTiltedOrder
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterTiltedDate
import QG.Scalar.Measurements.Stations.Optics.SourceGreenSupport

/-! Interior placement of shallow tilted seed graphs, uniformly over directions. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- A single open quotient subpatch contains the entire positive-radius,
pre-rim part of each sufficiently shallow tilt. Every unit direction over
this subpatch maps to the interior of the same canonical diamond. -/
theorem SeedDiamondRawInputs.seedMaster_tiltedInterior
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationConeControl D →
      ∃ t > 0, ∀ s ∈ Ioc 0 t, ∃ O : Set QuotientPoint,
        IsOpen O ∧ O ⊆ D.patch ∧
        (∀ r ∈ Ioo 0 P.rim, (s * (P.rim - r),r) ∈ O) ∧
        ∀ p ∈ O, ∀ n : Space3, ‖n‖ = 1 → radialMap P.q p n ∈ D.domain := by
  intro D h
  obtain ⟨t,ht,hTilt⟩ := P.seedMaster_tiltedDate
  let F (a : QuotientPoint × Angle) := radialMap P.q a.1 a.2.val
  let E : Set QuotientPoint := {a | a ∈ D.patch ∧ ∀ n : Angle, F (a,n) ∈ D.domain}
  have hAngle : IsCompact (univ : Set Angle) := by
    let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
    exact isCompact_univ
  have hDomain : IsOpen D.domain := stationCone_open D
  have hInterior (a : QuotientPoint) (ha : a ∈ D.patch)
      (hSphere : ∀ n : Angle, F (a,n) ∈ D.domain) : a ∈ interior E := by
    have hQ := ((D.chart.2.2.1 0).1.contDiffAt (D.chart.1.mem_nhds ha)).continuousAt
    have hNear : ∀ᶠ p in 𝓝 a, ∀ n ∈ (univ : Set Angle), F (p,n) ∈ D.domain := by
      apply hAngle.eventually_forall_of_forall_eventually
      intro n _
      have hQa : ContinuousAt (fun p : QuotientPoint × Angle => P.q p.1) (a,n) :=
        hQ.comp continuous_fst.continuousAt
      have hNa : ContinuousAt (fun p : QuotientPoint × Angle => p.2.val) (a,n) :=
        (continuous_subtype_val.comp continuous_snd).continuousAt
      have hF : ContinuousAt F (a,n) := hQa.fst.prodMk (hQa.snd.smul hNa)
      exact hF.preimage_mem_nhds (hDomain.mem_nhds (hSphere n))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [D.chart.1.mem_nhds ha, hNear] with p hp hpNear
    exact ⟨hp, fun n => hpNear n (mem_univ n)⟩
  refine ⟨t, ht, fun s hs => ⟨interior E, isOpen_interior, ?_, ?_, ?_⟩⟩
  · exact fun _ ha => (interior_subset ha).1
  · intro r hr
    let u := s * (P.rim - r)
    have hRaw : (u,r) ∈ P.U ×ˢ P.S := ((hTilt s hs).1 r (Ioo_subset_Icc_self hr)).1
    apply hInterior (u,r) ⟨hRaw.1, hRaw.2, hr.1⟩
    intro n
    let p := radialMap P.q (u,r) n.val
    let q : Four := ((P.q (u,0)).1,0)
    have hpDate : p.1 ∈ D.slab := P.date (u,r) hRaw
    have hpPos : 0 ≤ p.1 := ((hTilt s hs).2.2.2 r ⟨hr.1.le, hr.2⟩).1.le
    have hqDate : q.1 ∈ D.slab := P.date (u,0) ⟨hRaw.1, P.arc ⟨le_rfl, P.rim_pos.le⟩⟩
    have hSlope : u / P.rim ∈ Ioc 0 t := by
      refine ⟨div_pos (mul_pos hs.1 (sub_pos.mpr hr.2)) P.rim_pos, ?_⟩
      apply (div_le_iff₀ P.rim_pos).mpr
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ hr.1.le) hs.1.le).trans
        (mul_le_mul_of_nonneg_right hs.2 P.rim_pos.le)
    have hqLt : q.1 < D.future := by
      change (P.q (u,0)).1 < P.future
      have hDate := ((hTilt (u / P.rim) hSlope).2.2.2 0 ⟨le_rfl, P.rim_pos⟩).2
      simpa only [sub_zero, div_mul_cancel₀ _ P.rim_pos.ne'] using hDate
    have hFuture : D.future ∈ D.slab :=
      D.regular.2.1 ⟨D.regular.2.2.1.le.trans D.regular.2.2.2.1.le, le_rfl⟩
    have hRay : Reaches D.g D.slab p q :=
      (P.seedMaster_leafNullBoundary hχ hz hRaw.1 ⟨hr.1,hr.2.le⟩
        (mem_sphere_zero_iff_norm.mp n.property)).1
    have hClosed : (p,q) ∈ closure (futureReachGraph (stationConeWait D)) := subset_closure hRay
    obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp
      (eventually_reaches_of_closed_future_clock h.solved h.interval
        (by norm_num : (0 : ℝ) ≤ 9) le_rfl (by norm_num : (0 : ℝ) < 1/4)
        h.speed h.vertical h.mixed hpDate hqDate hClosed hpDate hFuture (Or.inl ⟨rfl,hqLt⟩))
    have hUp : p ∈ interior {a | Reaches D.g D.slab a (D.future,0)} := by
      apply mem_interior_iff_mem_nhds.mpr
      exact mem_of_superset hU fun a ha =>
        hUV (show (a,(D.future,0)) ∈ U ×ˢ V from ⟨ha, mem_of_mem_nhds hV⟩)
    exact h.upper hz rfl rfl hpDate hpPos hUp
  · intro p hp n hn
    exact (interior_subset hp).2 ⟨n, mem_sphere_zero_iff_norm.mpr hn⟩

end QG.Scalar.Laboratory
