import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterTiltedDate
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterTiltedSeparationOrder

/-! Compact sources on either side of a tilted graph have the required
one-sided causal separation on spacetime neighborhoods of the graph. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry QG.Scalar.Measurements.Stations
open private closed_futureReachGraph_order from QG.Scalar.Geometry.Spacetime.ClosedCausalPushupUniform

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- Each compact source wholly on one strict side of a sufficiently shallow
tilt has no causal reach to the graph in the corresponding direction, on
a spacetime neighborhood of each positive-radius, pre-rim graph point. -/
theorem SeedDiamondRawInputs.seedMaster_tiltedSeparation
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationConeControl D →
      ∃ t > 0, ∀ s ∈ Ioc 0 t, ∀ K : Set Four, IsCompact K →
        ((∀ y ∈ K, ∃ p ∈ Ioo 0 (s*P.rim) ×ˢ Ioo 0 P.rim,
            ∃ n : Space3, ‖n‖ = 1 ∧ y = radialMap P.q p n ∧ p.1 < s*(P.rim-p.2)) →
          ∀ r ∈ Ioo 0 P.rim, ∀ m : Space3, ‖m‖ = 1 →
            ∀ᶠ w in 𝓝 (radialMap P.q (s*(P.rim-r),r) m),
              ∀ y ∈ K, ¬ Reaches D.g D.slab y w) ∧
        ((∀ y ∈ K, ∃ p ∈ Ioo 0 (s*P.rim) ×ˢ Ioo 0 P.rim,
            ∃ n : Space3, ‖n‖ = 1 ∧ y = radialMap P.q p n ∧ s*(P.rim-p.2) < p.1) →
          ∀ r ∈ Ioo 0 P.rim, ∀ m : Space3, ‖m‖ = 1 →
            ∀ᶠ w in 𝓝 (radialMap P.q (s*(P.rim-r),r) m),
              ∀ y ∈ K, ¬ Reaches D.g D.slab w y) := by
  intro D h
  obtain ⟨t₀,ht₀,hTilt⟩ := P.seedMaster_tiltedDate
  obtain ⟨δ,hδ,hStrip,hClock⟩ := P.seedMaster_closedTiltedOrder hχ hz h
  have hRadialDate (u : ℝ) (hu : u ∈ P.U) :
      StrictAntiOn (fun r => (P.q (u,r)).1) (Icc 0 P.rim) := by
    have hPatch (r : ℝ) (hr : r ∈ Icc 0 P.rim) : (u,r) ∈ P.U ×ˢ P.S := ⟨hu,P.arc hr⟩
    have hSmooth : ContDiffOn ℝ ∞ (fun r => (P.q (u,r)).1) (Icc 0 P.rim) :=
      P.smooth.fst.comp (contDiffOn_const.prodMk contDiffOn_id) hPatch
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hSmooth.continuousOn
    intro r hr
    obtain ⟨_,d,hd,hRay⟩ := P.ray (u,r) (hPatch r (interior_subset hr))
    have hD : HasDerivAt (fun r => (P.q (u,r)).1) (-d) r := by
      simpa using hRay.hasFDerivAt.fst.hasDerivAt
    rw [hD.deriv]
    exact neg_lt_zero.mpr hd
  let t := min t₀ ((δ / 2) / P.rim)
  have ht : 0 < t := lt_min ht₀ (div_pos (half_pos hδ) P.rim_pos)
  refine ⟨t,ht,?_⟩
  intro s hs K hK
  let G (r : ℝ) : QuotientPoint := (s*(P.rim-r),r)
  let f (r : ℝ) := (P.q (G r)).1
  let B := Ioo 0 (s*P.rim) ×ˢ Ioo 0 P.rim
  let W := Ioo (-δ) δ ×ˢ Ioc 0 P.rim
  have hSlope : s ∈ Ioc 0 t₀ := ⟨hs.1,hs.2.trans (min_le_left _ _)⟩
  have hSmall : s*P.rim ≤ δ/2 :=
    (le_div_iff₀ P.rim_pos).mp (hs.2.trans (min_le_right _ _))
  have hAnti : StrictAntiOn f (Icc 0 P.rim) := (hTilt s hSlope).2.1
  have hClockStrip (u : ℝ) (h₀ : 0 < u) (hR : u < s*P.rim) : u ∈ Ioo (-δ) δ :=
    ⟨(neg_lt_zero.mpr hδ).trans h₀, (hR.trans_le hSmall).trans (half_lt_self hδ)⟩
  have hB : B ⊆ W := fun _ hp => ⟨hClockStrip _ hp.1.1 hp.1.2, hp.2.1, hp.2.2.le⟩
  have hGraph (r : ℝ) (hr : r ∈ Ioo 0 P.rim) : G r ∈ B := by
    exact ⟨⟨mul_pos hs.1 (sub_pos.mpr hr.2),
      mul_lt_mul_of_pos_left (sub_lt_self _ hr.1) hs.1⟩,hr⟩
  have hCross (p : QuotientPoint) (hp : p ∈ B) :
      ∃ v ∈ Ioo 0 P.rim, G v = (p.1,v) := by
    have h₀ : 0 < p.1 / s := div_pos hp.1.1 hs.1
    have hR : p.1 / s < P.rim := (div_lt_iff₀ hs.1).mpr (by simpa [mul_comm] using hp.1.2)
    let v := P.rim - p.1 / s
    refine ⟨v,⟨sub_pos.mpr hR,sub_lt_self _ h₀⟩,Prod.ext ?_ rfl⟩
    change s * (P.rim - (P.rim - p.1/s)) = p.1
    rw [sub_sub_cancel, mul_comm, div_mul_cancel₀ _ hs.1.ne']
  have hBelow (p : QuotientPoint) (hp : p ∈ B) (hside : p.1 < s*(P.rim-p.2))
      (r : ℝ) (hr : r ∈ Ioo 0 P.rim) {n m : Space3} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) :
      (radialMap P.q p n, radialMap P.q (G r) m) ∉
        closure (futureReachGraph (stationConeWait D)) := by
    intro hCl
    obtain ⟨v,hv,he⟩ := hCross p hp
    have heClock : (G v).1 = p.1 := by rw [he]
    have hpv : p.2 < v := by
      rw [← heClock] at hside
      change s*(P.rim-v) < s*(P.rim-p.2) at hside
      have h := lt_of_mul_lt_mul_left hside hs.1.le
      linarith only [h]
    have hvr : v ≤ r := by
      have h := hClock p (hB hp) (G r) (hB (hGraph r hr)) n m hn hm hCl
      rw [← heClock] at h
      change s*(P.rim-r) ≤ s*(P.rim-v) at h
      have h' := le_of_mul_le_mul_left h hs.1
      linarith only [h']
    have hSep : f v < (P.q p).1 := by
      change (P.q (G v)).1 < (P.q p).1
      rw [he]
      exact hRadialDate p.1 (hStrip (hB hp).1)
        (Ioo_subset_Icc_self hp.2) (Ioo_subset_Icc_self hv) hpv
    have hDate : (P.q p).1 ≤ f r := closed_futureReachGraph_order h.speed hCl
    exact (hDate.trans ((hAnti.antitoneOn (Ioo_subset_Icc_self hv)
      (Ioo_subset_Icc_self hr) hvr))).not_gt hSep
  have hAbove (p : QuotientPoint) (hp : p ∈ B) (hside : s*(P.rim-p.2) < p.1)
      (r : ℝ) (hr : r ∈ Ioo 0 P.rim) {n m : Space3} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) :
      (radialMap P.q (G r) m, radialMap P.q p n) ∉
        closure (futureReachGraph (stationConeWait D)) := by
    intro hCl
    obtain ⟨v,hv,he⟩ := hCross p hp
    have heClock : (G v).1 = p.1 := by rw [he]
    have hvp : v < p.2 := by
      rw [← heClock] at hside
      change s*(P.rim-p.2) < s*(P.rim-v) at hside
      have h := lt_of_mul_lt_mul_left hside hs.1.le
      linarith only [h]
    have hrv : r ≤ v := by
      have h := hClock (G r) (hB (hGraph r hr)) p (hB hp) m n hm hn hCl
      rw [← heClock] at h
      change s*(P.rim-v) ≤ s*(P.rim-r) at h
      have h' := le_of_mul_le_mul_left h hs.1
      linarith only [h']
    have hSep : (P.q p).1 < f v := by
      change (P.q p).1 < (P.q (G v)).1
      rw [he]
      exact hRadialDate p.1 (hStrip (hB hp).1)
        (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hp.2) hvp
    have hDate : f r ≤ (P.q p).1 := closed_futureReachGraph_order h.speed hCl
    exact ((hAnti.antitoneOn (Ioo_subset_Icc_self hr)
      (Ioo_subset_Icc_self hv) hrv).trans hDate).not_gt hSep
  constructor
  · intro hKSide r hr m hm
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    obtain ⟨p,hp,n,hn,rfl,hside⟩ := hKSide y hy
    have hNot := hBelow p hp hside r hr hn hm
    let O : Set (Four × Four) :=
      (Prod.swap ⁻¹' closure (futureReachGraph (stationConeWait D)))ᶜ
    have hO : IsOpen O := (isClosed_closure.preimage continuous_swap).isOpen_compl
    have hMem : (radialMap P.q (G r) m, radialMap P.q p n) ∈ O := hNot
    have hNear : ∀ᶠ w in 𝓝 (radialMap P.q (G r) m, radialMap P.q p n), w ∈ O :=
      hO.mem_nhds hMem
    exact hNear.mono fun _ hw hW => hw (subset_closure hW)
  · intro hKSide r hr m hm
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    obtain ⟨p,hp,n,hn,rfl,hside⟩ := hKSide y hy
    have hNot := hAbove p hp hside r hr hn hm
    have hNear : ∀ᶠ w in 𝓝 (radialMap P.q (G r) m, radialMap P.q p n),
        w ∉ closure (futureReachGraph (stationConeWait D)) :=
      isClosed_closure.isOpen_compl.mem_nhds hNot
    exact hNear.mono fun _ hw hW => hw (subset_closure hW)

end QG.Scalar.Laboratory
