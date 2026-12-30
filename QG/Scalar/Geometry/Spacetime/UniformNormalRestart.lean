import QG.Scalar.Geometry.Spacetime.NormalRestartTime

/-! Placement of a normal-chart restart profile at a trapped vertical tip. -/

noncomputable section
open Filter Set Matrix
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields

/-- A smooth normal chart and its velocity inverse for every base point in
one coordinate neighborhood. The geodesic family solves the actual spray. -/
structure LocalNormalCharts (A : Wait) (p : Four) where
  points : Set Four
  velocities : Set Four
  parameter : Set ℝ
  points_open : IsOpen points
  velocities_open : IsOpen velocities
  parameter_open : IsOpen parameter
  parameter_connected : IsPreconnected parameter
  center : p ∈ points
  duration : ℝ
  duration_pos : 0 < duration
  parameter_contains : Icc 0 duration ⊆ parameter
  flow : (Four × Four) × ℝ → Four × Four
  smooth_flow : ContDiffOn ℝ ∞ flow ((points ×ˢ velocities) ×ˢ parameter)
  flow_in_strip : ∀ q ∈ points, ∀ v ∈ velocities, ∀ t ∈ parameter, (flow ((q,v),t)).1.1 ∈ A.times
  flow_geodesic : ∀ q ∈ points, ∀ v ∈ velocities, ∀ t ∈ parameter,
    HasDerivAt (fun t' => flow ((q,v),t')) (geodesicSpray A.metric (flow ((q,v),t))) t
  flow_initial : ∀ q ∈ points, ∀ v ∈ velocities, flow ((q,v),0) = (q,v)
  log : Four × Four → Four
  smooth_log : ContDiffOn ℝ ∞ log (points ×ˢ points)
  log_maps : ∀ q ∈ points, ∀ r ∈ points, log (q,r) ∈ velocities
  log_inverse : ∀ q ∈ points, ∀ r ∈ points, (flow ((q,log (q,r)),duration)).1 = r
  log_diagonal : ∀ q ∈ points, log (q,q) = 0
  log_vertical : fderiv ℝ log (p,p) (0,(1,0)) = duration⁻¹ • ((1,0) : Four)

/-- A uniform normal chart supplies a positive restart profile in an
arbitrarily small neighborhood of an exterior extremum. The signed
vertical displacement picks the trapping tip while preserving positive
normal separation from the extremum. -/
theorem exists_restart_profile_at_exterior_extremum {c : Constants} {A : Wait}
    (hA : MarkedCausalControl (c := c) A)
    (hADM : ∀ p : Four, p.1 ∈ A.times → ∃ (h : Mat3) (N : ℝ) (V : Space3),
      h.PosDef ∧ A.metric p = assemble h N (fun j => V j))
    {O : Set Space3} {U : Set Four} (hU : IsSubdevelopment A O U)
    {p : Four} (hpDom : p ∈ A.domain O) (hpOut : p ∉ U)
    (hExt : ∀ q ∉ U, (q,p) ∈ closure (towardsMarkedSliceGraph A) → q = p)
    (G : LocalNormalCharts A p) {N : Set Four} (hN : N ∈ 𝓝 p) :
    ∃ (W : Set Four) (tip : Four) (τ : Four → ℝ),
      IsOpen W ∧ p ∈ W ∧ W ⊆ N ∧ W ⊆ A.domain O ∧ tip ∈ A.domain O ∧
      (∀ q ∉ U, (q,tip) ∈ closure (towardsMarkedSliceGraph A) → q ∈ W) ∧
      RestartTimeSeparation A W tip τ ∧ 0 < τ p := by
  have hpT := (interior_subset hpDom).1
  have hpN : p ∈ A.times ×ˢ (univ : Set Space3) := ⟨hpT,mem_univ _⟩
  have hMetric (i j : Index) : ContinuousAt (fun q => A.metric q i j) p :=
    (hA.solved.metric_smooth i j).continuousOn.continuousAt
      ((hA.solved.times_open.prod isOpen_univ).mem_nhds hpN)
  have hL := (G.smooth_log.contDiffAt ((G.points_open.prod G.points_open).mem_nhds
    (show (p,p) ∈ G.points ×ˢ G.points from ⟨G.center,G.center⟩))).differentiableAt (by simp)
  have hDiag : ∀ᶠ q in 𝓝 p, G.log (q,q) = 0 :=
    Filter.mem_of_superset (G.points_open.mem_nhds G.center) fun q hq => G.log_diagonal q hq
  have hPos := eventually_vertical_normal_interval_pos hMetric (hA.vertical p hpT)
    hL hDiag (inv_pos.mpr G.duration_pos) G.log_vertical
  let d (q : Four) := q.1-p.1
  have hdCont : Continuous d := continuous_fst.sub continuous_const
  have hd0 : d p = 0 := sub_self _
  have hd : Tendsto d (𝓝 p) (𝓝 0) := hd0 ▸ hdCont.continuousAt.tendsto
  have hDateLim : Tendsto (fun q : Four => q.1) (𝓝 p) (𝓝 p.1) := continuous_fst.continuousAt
  have hShift : ∀ᶠ q : Four in 𝓝 p, d q ≠ 0 → 0 < normalSquaredInterval A
      (p+d q • ((1,0) : Four)) (fun r => G.log (p+d q • ((1,0) : Four),r)) p :=
    hd.eventually (eventually_nhdsWithin_iff.mp hPos)
  have hpDate : p.1 ≠ A.time := fun he => hpOut (IsSubdevelopment.mem_of_domain_of_marked_date hU hpDom he)
  obtain ⟨sgn,hSgn,hP⟩ : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ ∀ᶠ q : Four in 𝓝 p,
      (sgn = 1 ∧ q.1 < A.time) ∨ (sgn = -1 ∧ A.time < q.1) := by
    rcases lt_or_gt_of_ne hpDate with hBelow | hAbove
    · exact ⟨1,Or.inl rfl,(hDateLim.eventually (isOpen_Iio.mem_nhds (show p.1 ∈ Iio A.time from hBelow))).mono
        (fun _ h => Or.inl ⟨rfl,h⟩)⟩
    · exact ⟨-1,Or.inr rfl,(hDateLim.eventually (isOpen_Ioi.mem_nhds (show p.1 ∈ Ioi A.time from hAbove))).mono
        (fun _ h => Or.inr ⟨rfl,h⟩)⟩
  have hNearDate : ∀ᶠ q : Four in 𝓝 p, q.1 ∈ Ioo (p.1-1) (p.1+1) :=
    continuous_fst.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds
      ⟨sub_lt_self _ zero_lt_one,lt_add_one _⟩)
  have hNearN : ∀ᶠ q in 𝓝 p, q ∈ N := hN
  have hNearD : ∀ᶠ q in 𝓝 p, q ∈ A.domain O := isOpen_interior.mem_nhds hpDom
  have hNearG : ∀ᶠ q in 𝓝 p, q ∈ G.points := G.points_open.mem_nhds G.center
  have hNear := hNearN.and (hNearD.and (hNearG.and (hNearDate.and (hP.and hShift))))
  obtain ⟨W,hW,hpW,hWSub,hConv⟩ := exists_causally_convex_neighborhood
    (C := 9) (by norm_num : (0 : ℝ) < 9)
    (fun q hq v hv hc => (hA.speed_bound _ hq _ hv hc).trans
      (mul_le_mul_of_nonneg_right hA.speed_le hv)) hNear
  have hWD : W ⊆ A.domain O := fun q hq => (hWSub hq).2.1
  have hWG : W ⊆ G.points := fun q hq => (hWSub hq).2.2.1
  have hSide (q : Four) (hq : q ∈ W) := (hWSub hq).2.2.2.2.1
  obtain ⟨tip,hTipW,hTipDom,_,hSame,hTipSide,_,hTrap⟩ :=
    exists_vertical_exterior_tip hA hU hW hpW hpDom hpOut hExt
  have hTipTime := (interior_subset hTipDom).1
  have hTipEq : p + d tip • ((1,0) : Four) = tip := by
    apply Prod.ext
    · change p.1 + (tip.1-p.1)*1 = tip.1
      ring
    · change p.2 + d tip • (0 : Space3) = tip.2
      simpa only [smul_zero,add_zero] using hSame.symm
  have hTipStrict : 0 < sgn*(p.1-tip.1) := by
    rcases hTipSide with ⟨hpAbove,htip⟩ | ⟨htip,hpBelow⟩
    · rcases hSide p hpW with ⟨_,hBelow⟩ | ⟨hs,_⟩
      · exact (hBelow.not_ge hpAbove.le).elim
      · simpa only [hs,neg_one_mul,neg_sub] using sub_pos.mpr htip
    · rcases hSide p hpW with ⟨hs,_⟩ | ⟨_,hAbove⟩
      · simpa only [hs,one_mul] using sub_pos.mpr htip
      · exact (hpBelow.not_ge hAbove.le).elim
  have hTipNe : d tip ≠ 0 := by
    intro he
    change tip.1-p.1 = 0 at he
    rw [sub_eq_zero.mp he,sub_self,mul_zero] at hTipStrict
    exact (lt_irrefl _ hTipStrict)
  let L (q : Four) := G.log (tip,q)
  let Z (z : Four × ℝ) := G.flow ((tip,z.1),z.2)
  have hRhoPos : 0 < normalSquaredInterval A tip L p := by
    have h := (hWSub hTipW).2.2.2.2.2 hTipNe
    simpa only [hTipEq,L] using h
  have hZ : ContDiffOn ℝ ∞ Z (G.velocities ×ˢ G.parameter) := G.smooth_flow.comp
    ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn
    (fun _ hz => ⟨⟨hWG hTipW,hz.1⟩,hz.2⟩)
  have hLS : ContDiffOn ℝ ∞ L W := G.smooth_log.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun q hq => ⟨hWG hTipW,hWG hq⟩)
  have hBound (q : Four) (hq : q ∈ W) : sgn*(q.1-tip.1) ≤ 2 := by
    have hQ := (hWSub hq).2.2.2.1
    have hT := (hWSub hTipW).2.2.2.1
    rcases hSgn with hs | hs
    · rw [hs,one_mul]
      linarith only [hQ.2,hT.1]
    · rw [hs,neg_one_mul]
      linarith only [hQ.1,hT.2]
  refine ⟨W,tip,signedRestartProfile tip sgn (normalSquaredInterval A tip L),hW,hpW,
    fun q hq => (hWSub hq).1,hWD,hTipDom,hTrap,?_,signedRestartProfile_pos hRhoPos hTipStrict⟩
  exact restartTimeSeparation_of_normal_chart hA hADM hW hConv
    (fun q hq => (interior_subset (hWD hq)).1) hTipTime (by norm_num) hSgn hSide hBound
    G.velocities_open G.parameter_open G.parameter_connected G.duration_pos G.parameter_contains
    hZ (fun v hv t ht => G.flow_in_strip tip (hWG hTipW) v hv t ht)
    (fun v hv t ht => G.flow_geodesic tip (hWG hTipW) v hv t ht)
    (fun v hv => G.flow_initial tip (hWG hTipW) v hv) hLS
    (fun q hq => G.log_maps tip (hWG hTipW) q (hWG hq))
    (fun q hq => G.log_inverse tip (hWG hTipW) q (hWG hq))

end QG.Scalar.Geometry
