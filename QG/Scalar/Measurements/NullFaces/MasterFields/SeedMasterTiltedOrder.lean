import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredDiamond

/-! Null boundaries and causal ordering on the signed incoming leaves. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry NativePilotAdmission
open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private seedRadius_extend from QG.Scalar.Measurements.NullFaces.Charts.SeedDiamondCausal

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- Each positive sphere on a signed incoming leaf lies on the null boundary
of that leaf's own vertex in the original regular slab. -/
theorem SeedDiamondRawInputs.seedMaster_leafNullBoundary
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {u r : ℝ} (hu : u ∈ P.U) (hr : r ∈ Ioc 0 P.rim) {n : Space3} (hn : ‖n‖ = 1) :
    let D := P.realize hχ hz
    QG.Canonical.Null.nullBoundary D.g D.slab
      (radialMap P.q (u,r) n) ((P.q (u,0)).1,0) := by
  intro D
  let a := (P.q (u,r)).1
  let d := (P.q (u,0)).1
  let Q (p : QuotientPoint) : QuotientPoint := ((P.q p).1 - a, (P.q p).2)
  let ψ := singletonPsi e z
  let α := singletonLapse e z
  let β := singletonShift e z
  let v (p : ℝ × ℝ × ℝ) := seedUpper_speed ψ α β (p.2.1 + a, p.2.2)
  have hChart (s : ℝ) (hs : s ∈ Icc 0 r) : (u,s) ∈ P.U ×ˢ P.S :=
    ⟨hu, P.arc ⟨hs.1, hs.2.trans hr.2⟩⟩
  have hQ : ContDiffOn ℝ ∞ Q (P.U ×ˢ P.S) :=
    (P.smooth.fst.sub contDiffOn_const).prodMk P.smooth.snd
  have hArc : ({u} : Set ℝ) ×ˢ Icc 0 r ⊆ P.U ×ˢ P.S := by
    rintro ⟨u',s⟩ hs
    have he : u' = u := hs.1
    subst u'
    exact hChart s hs.2
  have hQ0 : Q (u,0) = (d-a,0) :=
    Prod.ext rfl (P.fields.vertex u hu).1
  have hQr : Q (u,r) = (0,(P.q (u,r)).2) := Prod.ext (sub_self a) rfl
  have hRad (s : ℝ) (hs : s ∈ Ioc 0 r) : 0 < (Q (u,s)).2 :=
    (P.fields.orientation (u,s) (hChart s (Ioc_subset_Icc_self hs)) hs.1).1
  have hRay (p : QuotientPoint) (hp : p ∈ P.U ×ˢ P.S) :
      ∃ k > 0, HasDerivAt (fun s => Q (p.1,s)) (-k,v (p.1,(Q p).1,(Q p).2)*k) p.2 := by
    obtain ⟨_,k,hk,h⟩ := P.ray p hp
    refine ⟨k,hk,?_⟩
    simpa [Q, v, ψ, α, β] using
      (h.hasFDerivAt.fst.hasDerivAt.sub_const a).prodMk h.hasFDerivAt.snd.hasDerivAt
  obtain ⟨U,J,_,huU,hJ,hJArc,T,hT,_,hTD,hT0,hTEnd,hTPos,hBack,_⟩ :=
    seedIncoming_arealDateGraph (P.open_u.prod P.open_s) hQ hr.1 hArc hQ0 hQr hRad hRay
  have hI : Icc a d ⊆ D.slab := by
    intro t ht
    obtain ⟨s,hs,hQs⟩ := hBack (t-a) ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩
    have hDate := P.date (u,s) (hChart s hs)
    have he : (P.q (u,s)).1 = t := by
      have hfst := congrArg Prod.fst hQs
      change (P.q (u,s)).1 - a = t - a at hfst
      linarith only [hfst]
    exact he ▸ hDate
  have hOrder : a < d := by
    let f (s : ℝ) := (P.q (u,s)).1
    have hLine : ContDiffOn ℝ ∞ f (Icc 0 r) :=
      P.smooth.fst.comp (contDiffOn_const.prodMk contDiffOn_id) hChart
    have hAnti : StrictAntiOn f (Icc 0 r) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hLine.continuousOn
      intro s hs
      obtain ⟨_,k,hk,h⟩ := P.ray (u,s) (hChart s (interior_subset hs))
      have hf : HasDerivAt f (-k) s := by simpa using h.hasFDerivAt.fst.hasDerivAt
      rw [hf.deriv]
      exact neg_lt_zero.mpr hk
    exact hAnti ⟨le_rfl,hr.1.le⟩ ⟨hr.1.le,le_rfl⟩ hr.1
  have hTs : ContDiffOn ℝ 1 (fun t => T (u,t)) J :=
    (hT.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ ht => ⟨huU,ht⟩)).of_le (by simp)
  obtain ⟨R₀,hR₀,hGerm⟩ := seedRadius_extend hJ hJArc hTs
  let R (t : ℝ) := R₀ (t-a)
  have hSmooth : ContDiff ℝ 1 R := hR₀.comp (contDiff_id.sub contDiff_const)
  have hEq (t : ℝ) (ht : t ∈ Icc a d) : R t = T (u,t-a) :=
    (hGerm (t-a) ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 a⟩).eq_of_nhds
  have hStart : R a = (P.q (u,r)).2 := by
    rw [hEq a ⟨le_rfl,hOrder.le⟩,sub_self,hT0]
  have hEnd : R d = 0 := (hEq d ⟨hOrder.le,le_rfl⟩).trans hTEnd
  have hPos (t : ℝ) (ht : t ∈ Ico a d) : 0 < R t := by
    rw [hEq t (Ico_subset_Icc_self ht)]
    exact hTPos _ ⟨sub_nonneg.mpr ht.1,sub_lt_sub_right ht.2 a⟩
  have hDeriv (t : ℝ) (ht : t ∈ Icc a d) :
      HasDerivAt R (-(α (t,R t) / ψ (t,R t)^2 + β (t,R t))) t := by
    have hShift : t-a ∈ Icc 0 (d-a) := ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 a⟩
    have hOld := hTD u huU (t-a) (hJArc hShift)
    have hNew := (hOld.congr_of_eventuallyEq (hGerm (t-a) hShift)).comp_sub_const t a
    simpa only [v, sub_add_cancel, ← hEq t ht, seedUpper_speed] using hNew
  obtain ⟨hψC,hαC,hβC,_,_,_,hPositive,_,_,_⟩ := seedRaw_regularFields hχ hz P.regular
  have hMetric (t : ℝ) (ht : t ∈ Icc a d) (y : Space3) (hy : 0 < ‖y‖) :
      D.g (t,y) = pilotRadialADM (ψ (t,‖y‖)) (α (t,‖y‖)) (β (t,‖y‖)) (grazingUnitRadius y) :=
    facePast_radialMetric_of_regular hχ hz (P.regular t (hI ht)) hy
  have hψ (t : ℝ) (ht : t ∈ D.slab) (s : ℝ) : 0 < ψ (t,s) :=
    (hPositive (t,s) ⟨ht,mem_univ _⟩).1
  have hα (t : ℝ) (ht : t ∈ D.slab) (s : ℝ) : 0 < α (t,s) :=
    (hPositive (t,s) ⟨ht,mem_univ _⟩).2
  have h := pilotRadialArrival_incoming_nullBoundary D.regular.1 hI hI hMetric hψ hα
    (hψC.of_le (by simp)) (hαC.of_le (by simp)) (hβC.of_le (by simp))
    hSmooth hEnd hPos hDeriv (show a ∈ Ico a d from ⟨le_rfl,hOrder⟩) hn
  simpa only [hStart,radialMap] using h

/-- The vertex date is strictly decreasing in the incoming coordinate
on a common interval around the original cone. -/
theorem SeedDiamondRawInputs.seedMaster_tiltedAxis
    (P : SeedDiamondRawInputs e z τ b) :
    ∃ δ > 0, Ioo (-δ) δ ⊆ P.U ∧
      StrictAntiOn (fun u => (P.q (u,0)).1) (Ioo (-δ) δ) := by
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp (P.open_u.mem_nhds P.zero_u)
  have hStrip : Ioo (-δ) δ ⊆ P.U := fun _ ht => hBall (by
    simpa only [Real.ball_eq_Ioo,zero_sub,zero_add] using ht)
  have hZero : (0 : ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
  let f (u : ℝ) := (P.q (u,0)).1
  have hSmooth : ContDiffOn ℝ ∞ f P.U :=
    P.smooth.fst.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hu => ⟨hu,hZero⟩)
  have hAnti : StrictAntiOn f (Ioo (-δ) δ) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) (hSmooth.continuousOn.mono hStrip)
    intro u hu
    have hTime := (hSmooth.contDiffAt (P.open_u.mem_nhds (hStrip (interior_subset hu)))).differentiableAt
      (by simp)
    have hAxis : HasDerivAt (fun w => radialMap P.q (w,0) 0) (deriv f u,0) u := by
      simpa only [f,radialMap,smul_zero] using hTime.hasDerivAt.prodMk (hasDerivAt_const u (0 : Space3))
    have hSign := (P.fields.vertex u (hStrip (interior_subset hu))).2.1
    rwa [hAxis.deriv] at hSign
  exact ⟨δ,hδ,hStrip,hAnti⟩

end QG.Scalar.Laboratory
