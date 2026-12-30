import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardDifference
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardSides
import QG.Scalar.Measurements.Stations.Rays.StationIncidentSource

/-! The one-sided Ward source and its homogeneous error on the original slab. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open Fields QG.Scalar.Geometry QG.Scalar.Laboratory
open private fieldEq_germ from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardImageRegularity

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ : ℝ} {z : Label} {χ : Test} {θ : Param}

private theorem ward_cutoff {g : Metric4} {φ : Function4} {v w : Source} {p : Four}
    (hm : v.1 =ᶠ[𝓝 p] w.1) (hf : v.2 =ᶠ[𝓝 p] w.2)
    (hw : ∀ᶠ q in 𝓝 p, HasDerivAt (fun a : ℝ => fieldEq c (g + a • w.1) (φ + a • w.2) q) 0 0) :
    ∀ᶠ q in 𝓝 p, HasDerivAt (fun a : ℝ => fieldEq c (g + a • v.1) (φ + a • v.2) q) 0 0 := by
  filter_upwards [hm.eventually_nhds,hf.eventually_nhds,hw] with q hq hk h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun a =>
    fieldEq_germ (hq.mono fun y hy => by simp [hy]) (hk.mono fun y hy => by simp [hy]))

/-- A compact carrier strictly below the cut has no causal past germ on the
cut. The slope bound is independent of the carrier and its distance to the cut. -/
private theorem ward_upper (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationConeControl D →
      ∃ t > 0, ∀ s ∈ Ioc 0 t, ∀ K : Set Four, IsCompact K →
        K ⊆ seedMasterRayImage P (Ioo 0 (s*P.rim) ×ˢ Ioo 0 P.rim) →
        ∀ W : Source, (∀ p : Four, p.1 ∈ D.slab → (W.1 p,W.2 p) ≠ 0 →
          ∃ q ∈ K, Reaches D.g D.slab p q) →
        ∀ r ∈ Ioc 0 P.rim, ∀ n : Space3, ‖n‖ = 1 →
          ZeroPerturbationGerm W (radialMap P.q (0,r) n) := by
  intro D hc
  obtain ⟨δ,hδ,_,hOrder⟩ := P.seedMaster_closedTiltedOrder hχ hz hc
  refine ⟨δ/P.rim,div_pos hδ P.rim_pos,?_⟩
  intro s hs K hK hStrip W hW r hr n hn
  have hSmall : s*P.rim ≤ δ := (le_div_iff₀ P.rim_pos).mp hs.2
  let X := radialMap P.q (0,r) n
  have hDate : X.1 ∈ D.slab := P.date (0,r) ⟨P.zero_u,P.arc (Ioc_subset_Icc_self hr)⟩
  have hPast : ∀ᶠ p in 𝓝 X, ∀ y ∈ K, ¬ Reaches D.g D.slab p y := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    obtain ⟨q,hq,m,hm,rfl⟩ := hStrip hy
    have hNot : (X,radialMap P.q q m) ∉ closure (futureReachGraph (stationConeWait D)) :=
      fun h => hq.1.1.not_ge (hOrder (0,r) ⟨⟨neg_lt_zero.mpr hδ,hδ⟩,hr⟩ q
        ⟨⟨(neg_lt_zero.mpr hδ).trans hq.1.1,hq.1.2.trans_le hSmall⟩,
          hq.2.1,hq.2.2.le⟩ n m hn hm h)
    have hNear : ∀ᶠ w in 𝓝 (X,radialMap P.q q m),
        w ∉ closure (futureReachGraph (stationConeWait D)) :=
      isClosed_closure.isOpen_compl.mem_nhds hNot
    exact hNear.mono fun _ hw h => hw (subset_closure h)
  have hzero : ∀ᶠ p in 𝓝 X, (W.1 p,W.2 p) = 0 := by
    filter_upwards [hPast,(D.regular.1.preimage continuous_fst).mem_nhds hDate] with p hp hd
    by_contra h
    obtain ⟨q,hq,hr⟩ := hW p hd h
    exact hp q hq hr
  exact ⟨hzero.mono fun _ h => congrArg Prod.fst h,hzero.mono fun _ h => congrArg Prod.snd h⟩

/-- Cut off a local solution, split its complete Euler image, and take the
future-side source. Its signed Green response agrees on every open tilted
graph germ with the local solution plus one homogeneous field. This field
vanishes on all positive cut germs, including the rim. -/
theorem seedMaster_wardSwitch (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationConeControl D →
    ∃ t > 0, ∀ s ∈ Ioc 0 t, ∀ O : Set QuotientPoint,
      IsOpen O → O ⊆ D.patch → O ⊆ Ioo 0 (s*P.rim) ×ˢ Ioo 0 P.rim →
      seedMasterRayImage P O ⊆ D.domain → ∀ V v : Source,
      MetricSource v.1 → HasCompactSupport v.2 → (∀ n : ℕ, ContDiff ℝ n v.2) →
      locus v ⊆ seedMasterRayImage P O →
      (∀ r ∈ Ioo 0 P.rim, ∀ n : Space3, ‖n‖ = 1 →
        let y := radialMap P.q (s*(P.rim-r),r) n
        v.1 =ᶠ[𝓝 y] V.1 ∧ v.2 =ᶠ[𝓝 y] V.2) →
      (∀ r ∈ Ioo 0 P.rim, ∀ n : Space3, ‖n‖ = 1 →
        ∀ᶠ q in 𝓝 (radialMap P.q (s*(P.rim-r),r) n),
          HasDerivAt (fun a : ℝ => fieldEq c (D.g + a • V.1) (D.field + a • V.2) q) 0 0) →
      ∀ E : StationEquatorFamily D, ∃ (J : StationCompactSource D) (W : Source) (K : Set Four),
        IsCompact K ∧ K ⊆ seedMasterRayImage P O ∧
        (∀ n : ℕ, ContDiffOn ℝ n W.1 (Prod.fst ⁻¹' D.slab) ∧
          ContDiffOn ℝ n W.2 (Prod.fst ⁻¹' D.slab)) ∧
        (∀ p : Four, p.1 ∈ D.slab → (W.1 p).IsSymm ∧
          HasDerivAt (fun a : ℝ => fieldEq c (D.g + a • W.1) (D.field + a • W.2) p) 0 0) ∧
        (∀ p : Four, p.1 ∈ D.slab → (W.1 p,W.2 p) ≠ 0 → ∃ q ∈ K, Reaches D.g D.slab p q) ∧
        (∀ r ∈ Ioc 0 P.rim, ∀ n : Space3, ‖n‖ = 1 →
          ZeroPerturbationGerm W (radialMap P.q (0,r) n)) ∧
        ∀ r ∈ Ioo 0 P.rim, ∀ n : Space3, ‖n‖ = 1 →
          let y := radialMap P.q (s*(P.rim-r),r) n
          (E.A J.slab-E.R J.slab).1 =ᶠ[𝓝 y] (V+W).1 ∧
          (E.A J.slab-E.R J.slab).2 =ᶠ[𝓝 y] (V+W).2 := by
  intro D hc
  obtain ⟨t,ht,hSplit⟩ := seedMaster_wardSides P hχ hz hc
  obtain ⟨u,hu,hUpper⟩ := ward_upper P hχ hz hc
  refine ⟨min t u,lt_min ht hu,?_⟩
  intro s hs O hO hPatch hStrip hDomain V v hv hC hS hL he hEuler E
  obtain ⟨J,B,hJ,hB,hEv,hJL,hBL,hZero⟩ := hSplit s ⟨hs.1,hs.2.trans (min_le_left _ _)⟩
    O hO hPatch hStrip hDomain v hv hC hS hL (fun r hr n hn =>
      ward_cutoff (v := v) (w := V) (he r hr n hn).1 (he r hr n hn).2 (hEuler r hr n hn))
  let i : StationCompactSource D := ⟨J,hJ⟩
  let k : StationCompactSource D := ⟨B,hB⟩
  let W := E.A i.slab + E.A k.slab - v
  let K := locus J ∪ (locus B ∪ locus v)
  have hK : IsCompact K := (completeSource_locus_compact hJ.1).union
    ((completeSource_locus_compact hB.1).union (hv.1.union hC))
  have hSub : K ⊆ seedMasterRayImage P O := by
    rintro p (hp | hp | hp)
    · obtain ⟨q,hq,n,hn,hpq⟩ := hJL hp
      exact ⟨q,hq.1,n,hn,hpq⟩
    · obtain ⟨q,hq,n,hn,hpq⟩ := hBL hp
      exact ⟨q,hq.1,n,hn,hpq⟩
    · exact hL hp
  obtain ⟨hReg,hSol,hPast⟩ := seedMaster_wardDifference_fields E hJ hB hv hS hEv
  refine ⟨i,W,K,hK,hSub,hReg,hSol,hPast,
    hUpper s ⟨hs.1,hs.2.trans (min_le_right _ _)⟩ K hK ?_ W hPast,?_⟩
  · intro p hp
    obtain ⟨q,hq,n,hn,hpq⟩ := hSub hp
    exact ⟨q,hStrip hq,n,hn,hpq⟩
  · intro r hr n hn y
    obtain ⟨hR,hA⟩ := hZero (E.R i.slab) (E.A k.slab) (E.green i.slab).1 (E.green k.slab).2.1
      r hr n hn
    obtain ⟨hm,hf⟩ := seedMaster_wardDifference_germ E i.slab k.slab v hR hA
    obtain ⟨he₁,he₂⟩ := he r hr n hn
    exact ⟨hm.trans (he₁.add (EventuallyEq.refl _ W.1)),
      hf.trans (he₂.add (EventuallyEq.refl _ W.2))⟩

end QG.Scalar.Measurements.Stations
