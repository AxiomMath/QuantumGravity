import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredDiamond
import QG.Scalar.Fields.Slices.WaitSourceReciprocity

/-! Separation of compact source support from the physical rim of the
original signed seed diamond in both causal directions. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Fields
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open NativePilotAdmission
open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private seedRadius_extend from QG.Scalar.Measurements.NullFaces.Charts.SeedDiamondCausal
open private norm_radial from QG.Scalar.Measurements.Survey.Apparatus.PilotBondiFace

set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {D : Diamond e b z}

/-- An open rim neighborhood in the slab that misses both causal images
of the source gives both zero germs of the original Green difference. -/
theorem faceWard_greenRim_of_causalSeparation {J R A : Source}
    (hR : Green c D.g D.field D.slab J R true) (hA : Green c D.g D.field D.slab J A false)
    {U : Set Four} (hU : IsOpen U) (hRim : rimSphere b ⊆ U)
    (hDate : U ⊆ Prod.fst ⁻¹' D.slab)
    (hSep : ∀ p ∈ U, ∀ q ∈ locus J, ¬Reaches D.g D.slab p q ∧ ¬Reaches D.g D.slab q p) :
    (∀ p ∈ U, (A - R).1 p = 0 ∧ (A - R).2 p = 0) ∧
      ∀ n : Angle, ZeroPerturbationGerm (A - R) (0,b • n.val) := by
  have hZero (p : Four) (hp : p ∈ U) : (A - R).1 p = 0 ∧ (A - R).2 p = 0 := by
    have ha : (A.1 p,A.2 p) = 0 := by
      by_contra! h
      obtain ⟨q,hq,hReach⟩ := (hA.2 p (hDate hp)).2.2 h
      exact (hSep p hp q hq).1 hReach
    have hr : (R.1 p,R.2 p) = 0 := by
      by_contra! h
      obtain ⟨q,hq,hReach⟩ := (hR.2 p (hDate hp)).2.2 h
      exact (hSep p hp q hq).2 hReach
    exact ⟨sub_eq_zero.mpr ((congrArg Prod.fst ha).trans (congrArg Prod.fst hr).symm),
      sub_eq_zero.mpr ((congrArg Prod.snd ha).trans (congrArg Prod.snd hr).symm)⟩
  refine ⟨hZero,fun n => ?_⟩
  have hIn : (0,b • n.val) ∈ rimSphere b := ⟨rfl,norm_radial (by simp) D.regular.2.2.2.2.1⟩
  have hN := hU.mem_nhds (hRim hIn)
  exact ⟨mem_of_superset hN fun p hp => (hZero p hp).1,
    mem_of_superset hN fun p hp => (hZero p hp).2⟩

/-- Time reflection preserves the actual two-tip open interior. -/
private theorem ward_reflect_interior {g : Metric4} {I : Set ℝ} {T : ℝ}
    (hI : ∀ t ∈ I, -t ∈ I)
    (hMetric : ∀ p : Four, p.1 ∈ I → ∀ v : Four,
      metricPair (g (reflectADML p)) (-reflectADML v) (-reflectADML v) = metricPair (g p) v v) :
    MapsTo reflectADML
      (interior {p | Reaches g I (-T,0) p ∧ Reaches g I p (T,0)})
      (interior {p | Reaches g I (-T,0) p ∧ Reaches g I p (T,0)}) := by
  let C : Set Four := {p | Reaches g I (-T,0) p ∧ Reaches g I p (T,0)}
  have hC : MapsTo reflectADML C C := by
    intro p hp
    exact ⟨by simpa using seedArrival_reaches_reflection hI hMetric hp.2,
      by simpa using seedArrival_reaches_reflection hI hMetric hp.1⟩
  have hPre : reflectADML ⁻¹' C = C := by
    ext p
    exact ⟨fun hp => by simpa using hC hp,fun hp => hC hp⟩
  intro p hp
  change reflectADML p ∈ interior C
  apply mem_interior_iff_mem_nhds.mpr
  have hNear : C ∈ 𝓝 (reflectADML (reflectADML p)) := by
    simpa using mem_interior_iff_mem_nhds.mp hp
  have h := reflectADML.continuous.continuousAt.preimage_mem_nhds hNear
  rwa [hPre] at h

private theorem ward_past_tipDate {g : Metric4} {I : Set ℝ} {T : ℝ} {p : Four}
    (hp : p ∈ interior {q | Reaches g I q (T,0)}) : p.1 < T := by
  let F : ℝ → Four := fun t => (t,p.2)
  have hF : Continuous F := continuous_id.prodMk continuous_const
  have hNear : ∀ᶠ t in 𝓝 p.1, F t ∈ interior {q | Reaches g I q (T,0)} :=
    hF.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hp)
  have hBoth := (hNear.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] p.1, t ∈ Ioi p.1)
  obtain ⟨t,ht,ht'⟩ := hBoth.exists
  have hReach : Reaches g I (t,p.2) (T,0) :=
    interior_subset (s := {q | Reaches g I q (T,0)}) ht
  exact ht'.trans_le (reaches_time_le hReach)

private theorem ward_inward_parameter (E : SeedDiamondRawInputs e z τ b)
    {P J : Set ℝ} (hP : IsOpen P) (hP₀ : 0 ∈ P)
    (hSpan : Icc 0 E.future ⊆ J) {R : ℝ × ℝ → ℝ}
    (hR : ContDiffOn ℝ ∞ R (P ×ˢ J))
    (hRead : ∀ u ∈ P, ∀ t ∈ J, ∃ s, (u,s) ∈ E.U ×ˢ E.S ∧ E.q (u,s) = (t,R (u,t)))
    (hPos : ∀ t ∈ Ico 0 E.future, 0 < R (0,t)) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ P ∧ R (u,0) < R (0,0) := by
  let T (u : ℝ) := (E.q (u,0)).1
  have hS₀ := E.arc ⟨le_rfl,E.rim_pos.le⟩
  have hT (u : ℝ) (hu : u ∈ E.U) : DifferentiableAt ℝ T u := by
    have h : DifferentiableAt ℝ (fun q : QuotientPoint => (E.q q).1) (u,0) :=
      (E.smooth.contDiffAt ((E.open_u.prod E.open_s).mem_nhds
        (show (u,0) ∈ E.U ×ˢ E.S from ⟨hu,hS₀⟩))).fst.differentiableAt (by simp)
    have hL : DifferentiableAt ℝ (fun s : ℝ => (s,(0 : ℝ))) u :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    have hComp : DifferentiableAt ℝ
        ((fun q : QuotientPoint => (E.q q).1) ∘ (fun s : ℝ => (s,(0 : ℝ)))) u :=
      DifferentiableAt.comp u h hL
    exact hComp
  have hNeg : deriv T 0 < 0 := by
    have h := (E.fields.vertex 0 E.zero_u).2.1
    have hLine (u : ℝ) : radialMap E.q (u,0) (0 : Space3) = (T u,0) := by
      simp [radialMap,T]
    simp_rw [hLine] at h
    simpa only [((hT 0 E.zero_u).hasDerivAt.prodMk
      (hasDerivAt_const 0 (0 : Space3))).deriv] using h
  have hT₀ : T 0 = E.future := congrArg Prod.fst E.tip
  have hContinuous : ContinuousAt T 0 := (hT 0 E.zero_u).continuousAt
  have hSlope := (hT 0 E.zero_u).hasDerivAt.tendsto_slope_zero_right
  have hSmall : ∀ᶠ u in 𝓝[>] (0 : ℝ), T u < E.future := by
    filter_upwards [hSlope.eventually_lt_const hNeg,
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with u hu hup
    rw [hT₀] at hu
    change 0 < u at hup
    have h := neg_of_mul_neg_right (show u⁻¹ * (T u - E.future) < 0 by
      simpa only [sub_zero,zero_add,smul_eq_mul] using hu) (inv_nonneg.mpr hup.le)
    linarith
  have hPositive : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < T u :=
    hContinuous.eventually_const_lt (by rw [hT₀]; exact E.future_mem.1)
  have hPN : ∀ᶠ u in 𝓝 0, u ∈ P := hP.mem_nhds hP₀
  have hUN : ∀ᶠ u in 𝓝 0, u ∈ E.U := E.open_u.mem_nhds E.zero_u
  filter_upwards [hPN.filter_mono nhdsWithin_le_nhds,
    hUN.filter_mono nhdsWithin_le_nhds, hSmall,
    hPositive.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with u hu huU huT huPos huSign
  have huTmem : T u ∈ Ico 0 E.future := ⟨huPos.le,huT⟩
  have hAxis : R (u,T u) = 0 := by
    obtain ⟨s,hs,hq⟩ := hRead u hu (T u) (hSpan (Ico_subset_Icc_self huTmem))
    have hAnti : StrictAntiOn (fun r => (E.q (u,r)).1) E.S := by
      apply strictAntiOn_of_deriv_neg E.convex_s
      · exact E.smooth.continuousOn.fst.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hr => ⟨huU,hr⟩)
      · intro r hr
        obtain ⟨d,hd,hD⟩ := (E.ray (u,r) ⟨huU,interior_subset hr⟩).2
        have ht : HasDerivAt (fun s => (E.q (u,s)).1) (-d) r := by
          simpa using hD.hasFDerivAt.fst.hasDerivAt
        rw [ht.deriv]
        exact neg_lt_zero.mpr hd
    have hDate := congrArg Prod.fst hq
    have hEq : s = 0 := hAnti.injOn hs.2 hS₀ hDate
    subst s
    exact (congrArg Prod.snd hq).symm.trans (E.fields.vertex u huU).1
  have hNe (t : ℝ) (ht : t ∈ J) : R (u,t) ≠ R (0,t) := by
    intro h
    obtain ⟨r,hr,hrq⟩ := hRead u hu t ht
    obtain ⟨s,hs,hsq⟩ := hRead 0 hP₀ t ht
    have heq := E.injective hr hs (hrq.trans (by rw [h,← hsq]))
    exact (ne_of_gt (show 0 < u from huSign)) (congrArg Prod.fst heq)
  refine ⟨hu,?_⟩
  by_contra! h
  let f (t : ℝ) := R (u,t) - R (0,t)
  have hSub : Icc 0 (T u) ⊆ J := (Icc_subset_Icc_right huT.le).trans hSpan
  have hC (v : ℝ) (hv : v ∈ P) : ContinuousOn (fun t => R (v,t)) (Icc 0 (T u)) :=
    hR.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hv,hSub ht⟩)
  have hf₁ : f (T u) ≤ 0 := by
    dsimp [f]
    rw [hAxis,zero_sub]
    exact neg_nonpos.mpr (hPos _ huTmem).le
  have hFC : ContinuousOn f (Icc 0 (T u)) := (hC u hu).sub (hC 0 hP₀)
  obtain ⟨t,ht,hf⟩ := intermediate_value_Icc' huPos.le hFC
    (show 0 ∈ Icc (f (T u)) (f 0) from ⟨hf₁,sub_nonneg.mpr h⟩)
  exact hNe t (hSub ht) (sub_eq_zero.mp hf)


private theorem ward_interior_radius {g : Metric4} {I : Set ℝ} {T ρ : ℝ}
    {p : Four} (hp : p ∈ interior {q | Reaches g I q (T,0)}) (hρ : 0 < ρ)
    (hExclude : ∀ r > ρ, ∀ n : Space3, ‖n‖ = 1 →
      ¬ Reaches g I (p.1,r • n) (T,0)) : ‖p.2‖ < ρ := by
  by_contra! h
  have hp₀ : p.2 ≠ 0 := norm_pos_iff.mp (hρ.trans_le h)
  let n := grazingUnitRadius p.2
  let f (r : ℝ) : Four := (p.1,r • n)
  have hf : Continuous f := continuous_const.prodMk (continuous_id.smul continuous_const)
  have hAt : f ‖p.2‖ = p := Prod.ext rfl (grazingUnitRadius_scale hp₀)
  have hNear : ∀ᶠ r in 𝓝 ‖p.2‖, f r ∈ interior {q | Reaches g I q (T,0)} :=
    hf.continuousAt.preimage_mem_nhds (by rw [hAt]; exact isOpen_interior.mem_nhds hp)
  have hBoth := (hNear.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] ‖p.2‖, r ∈ Ioi ‖p.2‖)
  obtain ⟨r,hr,hr'⟩ := hBoth.exists
  exact hExclude r (h.trans_lt hr') n (grazingUnitRadius_norm hp₀)
    (interior_subset (s := {q | Reaches g I q (T,0)}) hr)

private theorem ward_radius_extend {J : Set ℝ} (hJ : IsOpen J) {a b : ℝ}
    (hArc : Icc a b ⊆ J) {R : ℝ → ℝ} (hR : ContDiffOn ℝ 1 R J) :
    ∃ P : ℝ → ℝ, ContDiff ℝ 1 P ∧ ∀ t ∈ Icc a b, P =ᶠ[𝓝 t] R := by
  let f (t : ℝ) := a+t
  let g (t : ℝ) := t-a
  have hf : ContDiff ℝ 1 f := contDiff_const.add contDiff_id
  have hg : ContDiff ℝ 1 g := contDiff_id.sub contDiff_const
  have hfg (t : ℝ) : f (g t) = t := by dsimp [f,g]; ring
  have hArc' : Icc 0 (b-a) ⊆ f ⁻¹' J := by
    intro t ht
    apply hArc
    change a+t ∈ Icc a b
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨P,hPC,hPE⟩ := seedRadius_extend (hJ.preimage hf.continuous) hArc'
    (hR.comp hf.contDiffOn (mapsTo_preimage _ _))
  refine ⟨P ∘ g,hPC.comp hg,fun t ht => ?_⟩
  have ht' : g t ∈ Icc 0 (b-a) := ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 a⟩
  simpa only [Function.comp_def,hfg] using (hPE (g t) ht').comp_tendsto hg.continuous.continuousAt

private theorem ward_seed_futureSeparation (E : SeedDiamondRawInputs e z τ b)
    {χ : Test} {p : Param} (hχ : Completion χ) (hz : Seed c χ p z)
    {K : Set Four} (hK : IsCompact K)
    (hSub : K ⊆ interior {q | Reaches (QG.Canonical.waitMetric e [(z,0)] 0)
      (Ioo (-τ) τ) q (E.future,0)}) :
    ∃ U : Set Four, IsOpen U ∧ rimSphere b ⊆ U ∧ U ⊆ Prod.fst ⁻¹' Ioo (-τ) τ ∧
      ∀ q ∈ U, ∀ w ∈ K, ¬ Reaches (QG.Canonical.waitMetric e [(z,0)] 0) (Ioo (-τ) τ) q w := by
  let I := Ioo (-τ) τ
  let g := QG.Canonical.waitMetric e [(z,0)] 0
  have hI₀ : (0 : ℝ) ∈ I := E.tips_subset ⟨(neg_nonpos.mpr E.future_mem.1.le),E.future_mem.1.le⟩
  by_cases hNE : K.Nonempty
  · obtain ⟨last,hLast,hMax⟩ := hK.exists_isMaxOn hNE continuous_fst.continuousOn
    have hlt := ward_past_tipDate (hSub hLast)
    let m := max (E.future/2) last.1
    have hm : m ∈ Ioo 0 E.future :=
      ⟨(half_pos E.future_mem.1).trans_le (le_max_left _ _),max_lt (half_lt_self E.future_mem.1) hlt⟩
    have hTime (w : Four) (hw : w ∈ K) : w.1 ≤ m := (hMax hw).trans (le_max_right _ _)
    let ψ := singletonPsi e z
    let N := singletonLapse e z
    let V := singletonShift e z
    let speed := seedUpper_speed ψ N V
    obtain ⟨hψC,hNC,hVC,_,_,_,hPos,_,_,_⟩ := seedRaw_regularFields hχ hz E.regular
    have hψ (t : ℝ) (ht : t ∈ I) (r : ℝ) : 0 < ψ (t,r) :=
      (hPos _ ⟨ht,mem_univ _⟩).1
    have hN (t : ℝ) (ht : t ∈ I) (r : ℝ) : 0 < N (t,r) :=
      (hPos _ ⟨ht,mem_univ _⟩).2
    have hψ₁ : ContDiffOn ℝ 1 ψ (I ×ˢ univ) := hψC.of_le (by simp)
    have hN₁ : ContDiffOn ℝ 1 N (I ×ˢ univ) := hNC.of_le (by simp)
    have hV₁ : ContDiffOn ℝ 1 V (I ×ˢ univ) := hVC.of_le (by simp)
    have hMetric (t : ℝ) (ht : t ∈ I) (y : Space3) (hy : 0 < ‖y‖) :
        g (t,y) = pilotRadialADM (ψ (t,‖y‖)) (N (t,‖y‖)) (V (t,‖y‖)) (grazingUnitRadius y) :=
      facePast_radialMetric_of_regular hχ hz (E.regular t ht) hy
    have hCore : ({0} : Set ℝ) ×ˢ Icc 0 E.rim ⊆ E.U ×ˢ E.S := fun q hq =>
      ⟨(mem_singleton_iff.mp hq.1).symm ▸ E.zero_u,E.arc hq.2⟩
    obtain ⟨P,J,hP,hP₀,hJ,hSpan,R,hR,hRead,hRay,hR₀,hTip,hRPos,_,_⟩ :=
      seedIncoming_arealDateGraph (E.open_u.prod E.open_s) E.smooth E.rim_pos
        hCore E.tip E.equator
        (fun r hr => (E.fields.orientation (0,r) ⟨E.zero_u,E.arc (Ioc_subset_Icc_self hr)⟩ hr.1).1)
        (v := fun q : ℝ × ℝ × ℝ => speed q.2) (fun q hq => (E.ray q hq).2)
    have hRC (u : ℝ) (hu : u ∈ P) : ContDiffOn ℝ ∞ (fun t => R (u,t)) J :=
      hR.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ ht => ⟨hu,ht⟩)
    have h0J : (0 : ℝ) ∈ J := hSpan ⟨le_rfl,E.future_mem.1.le⟩
    have hAt0 := (hRC 0 hP₀).contDiffAt (hJ.mem_nhds h0J)
    have hNearPos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < R (0,t) :=
      hAt0.continuousAt.eventually_const_lt (by change 0 < R (0,0); rw [hR₀]; exact E.radius_pos)
    obtain ⟨δ,hδ,hNear⟩ := Metric.mem_nhds_iff.mp
      ((hNearPos.and (hJ.mem_nhds h0J)).and (isOpen_Ioo.mem_nhds hI₀))
    let a := -(δ/2)
    have ha : a < 0 := neg_lt_zero.mpr (half_pos hδ)
    have hNegDate (t : ℝ) (ht : t ∈ Icc a 0) : (0 < R (0,t) ∧ t ∈ J) ∧ t ∈ I := by
      apply hNear
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonpos ht.2]
      dsimp only [a] at ht
      linarith [ht.1]
    have hSpan' : Icc a E.future ⊆ J := by
      intro t ht
      rcases le_or_gt t 0 with h | h
      · exact (hNegDate t ⟨ht.1,h⟩).1.2
      · exact hSpan ⟨h.le,ht.2⟩
    have hDate : Icc a E.future ⊆ I :=
      Icc_subset_Ioo ((hNegDate a ⟨le_rfl,ha.le⟩).2.1) E.future_mem.2
    have hRPos' (t : ℝ) (ht : t ∈ Ico a E.future) : 0 < R (0,t) := by
      rcases le_or_gt t 0 with h | h
      · exact (hNegDate t ⟨ht.1,h⟩).1.1
      · exact hRPos t ⟨h.le,ht.2⟩
    obtain ⟨Q,hQC,hQE⟩ := ward_radius_extend hJ hSpan' ((hRC 0 hP₀).of_le (by simp))
    have hEq (t : ℝ) (ht : t ∈ Icc a E.future) : Q t = R (0,t) := (hQE t ht).eq_of_nhds
    have hQRay (t : ℝ) (ht : t ∈ Icc a E.future) :
        HasDerivAt Q (-speed (t,Q t)) t := by
      rw [hEq t ht]
      exact (hRay 0 hP₀ t (hSpan' ht)).congr_of_eventuallyEq (hQE t ht)
    have hBound (w : Four) (hw : w ∈ K) (hwDate : w.1 ∈ Icc a m) : ‖w.2‖ < R (0,w.1) := by
      have hDate' : w.1 ∈ Ico a E.future := ⟨hwDate.1,hwDate.2.trans_lt hm.2⟩
      rw [← hEq _ (Ico_subset_Icc_self hDate')]
      apply ward_interior_radius (hSub hw) (by rw [hEq _ (Ico_subset_Icc_self hDate')]; exact hRPos' _ hDate')
      intro r hr n hn
      exact pilotRadialArrival_incoming_excludes isOpen_Ioo hDate
        (fun t ht => hMetric t (hDate ht)) hψ hN hψ₁ hN₁ hV₁ hQC.continuous
        (by rw [hEq _ ⟨ha.le.trans E.future_mem.1.le,le_rfl⟩,hTip])
        (fun t ht => by rw [hEq _ (Ico_subset_Icc_self ht)]; exact hRPos' t ht)
        hQRay hDate' hr hn
    have hAm : Icc a m ⊆ J := (Icc_subset_Icc_right hm.2.le).trans hSpan'
    let OPos := (P ×ˢ J) ∩ {q | 0 < R q}
    have hOPos : IsOpen OPos := hR.continuousOn.isOpen_inter_preimage (hP.prod hJ) isOpen_Ioi
    have hOPosSub : ({0} : Set ℝ) ×ˢ Icc a m ⊆ OPos := by
      rintro ⟨u,t⟩ ⟨hu,ht⟩
      have hu' : u = 0 := hu
      subst u
      exact ⟨⟨hP₀,hAm ht⟩,hRPos' t ⟨ht.1,ht.2.trans_lt hm.2⟩⟩
    obtain ⟨Vp,Wp,hVp,_,hVp₀,hWp,hVpWp⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hOPos hOPosSub
    let L : Set Four := K ∩ Prod.fst ⁻¹' Icc a m
    have hL : IsCompact L := hK.inter_right (isClosed_Icc.preimage continuous_fst)
    let O := P ×ˢ (Prod.fst ⁻¹' J : Set Four)
    let gap (q : ℝ × Four) := R (q.1,q.2.1) - ‖q.2.2‖
    have hGap : ContinuousOn gap O :=
      (hR.continuousOn.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
        (fun _ hq => ⟨hq.1,hq.2⟩)).sub continuous_snd.snd.norm.continuousOn
    let OG := O ∩ gap ⁻¹' Ioi 0
    have hOG : IsOpen OG := hGap.isOpen_inter_preimage (hP.prod (hJ.preimage continuous_fst)) isOpen_Ioi
    have hOGSub : ({0} : Set ℝ) ×ˢ L ⊆ OG := by
      rintro ⟨u,w⟩ ⟨hu,hw⟩
      have hu' : u = 0 := hu
      subst u
      exact ⟨⟨hP₀,hAm hw.2⟩,sub_pos.mpr (hBound w hw.1 hw.2)⟩
    obtain ⟨Vg,Wg,hVg,_,hVg₀,hWg,hVgWg⟩ :=
      generalized_tube_lemma isCompact_singleton hL hOG hOGSub
    have hVN : ∀ᶠ u in 𝓝 (0 : ℝ), u ∈ Vp ∧ u ∈ Vg :=
      (show ∀ᶠ u in 𝓝 0, u ∈ Vp from hVp.mem_nhds (hVp₀ rfl)).and (hVg.mem_nhds (hVg₀ rfl))
    obtain ⟨u,⟨huP,huR⟩,huVp,huVg⟩ := ((ward_inward_parameter E hP hP₀ hSpan hR hRead hRPos).and
      (hVN.filter_mono nhdsWithin_le_nhds)).exists
    have hRu (t : ℝ) (ht : t ∈ Icc a m) : 0 < R (u,t) := (hVpWp ⟨huVp,hWp ht⟩).2
    have hGu (w : Four) (hw : w ∈ L) : ‖w.2‖ < R (u,w.1) :=
      sub_pos.mp (show 0 < gap (u,w) from (hVgWg ⟨huVg,hWg hw⟩).2)
    obtain ⟨B,hBC,hBE⟩ := ward_radius_extend hJ hAm ((hRC u huP).of_le (by simp))
    have hBEq (t : ℝ) (ht : t ∈ Icc a m) : B t = R (u,t) := (hBE t ht).eq_of_nhds
    have hBPos (t : ℝ) (ht : t ∈ Icc a m) : 0 ≤ B t := by rw [hBEq t ht]; exact (hRu t ht).le
    have hBRay (t : ℝ) (ht : t ∈ Icc a m) : HasDerivAt B (-speed (t,B t)) t := by
      rw [hBEq t ht]
      exact (hRay u huP t (hAm ht)).congr_of_eventuallyEq (hBE t ht)
    let U : Set Four := (Prod.fst ⁻¹' Ioo a m) ∩ {q | B q.1 < ‖q.2‖}
    have hU : IsOpen U :=
      (isOpen_Ioo.preimage continuous_fst).inter (isOpen_lt
        (hBC.continuous.comp continuous_fst) continuous_snd.norm)
    have hStrip : Icc a m ⊆ I := (Icc_subset_Icc_right hm.2.le).trans hDate
    refine ⟨U,hU,?_,fun q hq => hStrip (Ioo_subset_Icc_self hq.1),?_⟩
    · rintro ⟨t,y⟩ ⟨ht,hy⟩
      change t = 0 at ht
      change ‖y‖ = b at hy
      subst t
      refine ⟨⟨ha,hm.1⟩,?_⟩
      change B 0 < ‖y‖
      rw [hy,hBEq 0 ⟨ha.le,hm.1.le⟩,← hR₀]
      exact huR
    · intro q hq w hw hReach
      have hqDate : q.1 ∈ Icc a m := Ioo_subset_Icc_self hq.1
      have hwDate : w.1 ∈ Icc a m := ⟨hqDate.1.trans (reaches_time_le hReach),hTime w hw⟩
      have hChain := reaches_Icc_of_endpoints hReach hqDate hwDate
      have hSpeed : ContDiffOn ℝ 1 speed (I ×ˢ univ) :=
        (hN₁.div (hψ₁.pow 2) (fun q hq => pow_ne_zero 2 (hψ _ hq.1 _).ne')).add hV₁
      have hOut := pilotRadialADM_incoming_exterior (fun t ht => hMetric t (hStrip ht))
        (fun t ht r _ => hψ t (hStrip ht) r) (fun t ht r _ => hN t (hStrip ht) r)
        hBPos hBC.continuous hBRay
        (fun M _ => by
          obtain ⟨k,hk,hLip⟩ := pilotRadialArrival_radialLipschitz isOpen_Ioo hStrip (M := M) hSpeed
          refine ⟨k,hk,fun t ht r hr => ?_⟩
          have h := hLip t ht r ⟨(hBPos t ht).trans hr.1,hr.2⟩ (B t) ⟨hBPos t ht,hr.1.trans hr.2⟩
          rw [abs_of_nonneg (sub_nonneg.mpr hr.1)] at h
          exact (le_abs_self _).trans h)
        hChain hq.2
      rw [hBEq w.1 hwDate] at hOut
      exact (not_lt_of_gt (hGu w ⟨hw,hwDate⟩)) hOut
  · exact ⟨Prod.fst ⁻¹' I,isOpen_Ioo.preimage continuous_fst,
      (fun q hq => by change q.1 ∈ I; rw [hq.1]; exact hI₀),Subset.rfl,
      fun _ _ w hw => (hNE ⟨w,hw⟩).elim⟩


/-- Every compact subset of the actual two-tip interior of the original
signed seed diamond is causally separated, in both directions, from one
open spacetime neighborhood of its entire physical rim. -/
theorem faceWard_seedRim_causalSeparation (E : SeedDiamondRawInputs e z τ b)
    {χ : Test} {p : Param} (hχ : Completion χ) (hz : Seed c χ p z)
    {K : Set Four} (hK : IsCompact K) (hSub : K ⊆ (E.realize hχ hz).domain) :
    let D := E.realize hχ hz
    ∃ U : Set Four, IsOpen U ∧ rimSphere b ⊆ U ∧ U ⊆ Prod.fst ⁻¹' D.slab ∧
      ∀ q ∈ U, ∀ w ∈ K, ¬Reaches D.g D.slab q w ∧ ¬Reaches D.g D.slab w q := by
  let I := Ioo (-τ) τ
  let g := QG.Canonical.waitMetric e [(z,0)] 0
  let C : Set Four := {q | Reaches g I (-E.future,0) q ∧ Reaches g I q (E.future,0)}
  have hI (t : ℝ) (ht : t ∈ I) : -t ∈ I :=
    ⟨neg_lt_neg ht.2,by simpa only [neg_neg] using neg_lt_neg ht.1⟩
  have hMetric (q : Four) (hq : q.1 ∈ I) (v : Four) :
      metricPair (g (reflectADML q)) (-reflectADML v) (-reflectADML v) = metricPair (g q) v v :=
    seedArrival_waitMetric_reflection hz (E.regular q.1 hq) q.2 v
  have hDom : K ⊆ interior C := hSub
  have hRef := ward_reflect_interior (T := E.future) hI hMetric
  have hBig : K ∪ reflectADML '' K ⊆ interior {q | Reaches g I q (E.future,0)} :=
    (union_subset hDom ((hRef.mono_left hDom).image_subset)).trans
      (interior_mono (fun _ h => h.2))
  obtain ⟨U,hU,hRim,hDate,hFuture⟩ := ward_seed_futureSeparation E hχ hz
    (hK.union (hK.image reflectADML.continuous)) hBig
  let W : Set Four := U ∩ reflectADML ⁻¹' U
  refine ⟨W,hU.inter (hU.preimage reflectADML.continuous),?_,fun _ hq => hDate hq.1,
    fun q hq w hw => ⟨hFuture q hq.1 w (Or.inl hw),?_⟩⟩
  · intro q hq
    have hq' : reflectADML q ∈ rimSphere b := by
      rcases q with ⟨t,y⟩
      obtain ⟨ht,hy⟩ := hq
      change t = 0 at ht
      change ‖y‖ = b at hy
      subst t
      exact ⟨by simp,hy⟩
    exact ⟨hRim hq,hRim hq'⟩
  · intro h
    exact hFuture (reflectADML q) hq.2 (reflectADML w) (Or.inr ⟨w,hw,rfl⟩)
      (seedArrival_reaches_reflection hI hMetric h)

/-- The actual compact localized Ward Green wave on a realized seed
diamond has metric and scalar zero germs on the whole physical rim. -/
theorem faceWard_seedGreenDifference_rim (E : SeedDiamondRawInputs e z τ b)
    {χ : Test} {p : Param} (hχ : Completion χ) (hz : Seed c χ p z)
    {J R A : Source} (hJ : completeIn (E.realize hχ hz) J)
    (hR : Green c (E.realize hχ hz).g (E.realize hχ hz).field (E.realize hχ hz).slab J R true)
    (hA : Green c (E.realize hχ hz).g (E.realize hχ hz).field (E.realize hχ hz).slab J A false) :
    ∃ U : Set Four, IsOpen U ∧ rimSphere b ⊆ U ∧
      (∀ q ∈ U, (A - R).1 q = 0 ∧ (A - R).2 q = 0) ∧
      ∀ n : Angle, ZeroPerturbationGerm (A - R) (0,b • n.val) := by
  have hK : IsCompact (locus J) := hJ.1.1.1.union hJ.1.2.1
  obtain ⟨U,hU,hRim,hDate,hSep⟩ := faceWard_seedRim_causalSeparation E hχ hz hK hJ.2
  exact ⟨U,hU,hRim,faceWard_greenRim_of_causalSeparation hR hA hU hRim hDate hSep⟩

end QG.Scalar.Laboratory
