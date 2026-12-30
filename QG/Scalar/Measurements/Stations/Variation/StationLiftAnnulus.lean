import QG.Scalar.Measurements.Stations.Variation.StationLiftCauchy
import QG.Scalar.Measurements.Stations.Waves.StationWaveBase
import QG.Scalar.Measurements.Stations.Waves.StationWaveProbePath

/-! Forward propagation of annular data with the physical centrifugal potential. -/

noncomputable section

open Filter Set QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative
open private stationWaveResidual_regular from QG.Scalar.Measurements.Stations.Waves.StationWaveDifference
open private probePath_time_congr from QG.Scalar.Measurements.Stations.Waves.StationWaveProbePath

set_option autoImplicit false

private theorem stationLift_cutoff {Ω : Set (ℝ × ℝ)} (ho : IsOpen Ω)
    {K : Set ℝ} (hc : IsCompact K) (hs : ∀ r ∈ K, ((0:ℝ),r) ∈ Ω) :
    ∃ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      ∀ r ∈ K, χ =ᶠ[𝓝 (0,r)] fun _ => 1 := by
  let i : ℝ → ℝ × ℝ := fun r => (0,r)
  have hi : Continuous i := continuous_const.prodMk continuous_id
  have hK : i '' K ⊆ Ω := image_subset_iff.mpr fun r hr => hs r hr
  obtain ⟨L,hL,hKL,hLO⟩ := exists_compact_between (hc.image hi) ho hK
  obtain ⟨M,hM,hLM,hMO⟩ := exists_compact_between hL ho hLO
  obtain ⟨χ,hχ,_,hSupp,hOne⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) isOpen_interior hL.isClosed hLM
  have hSub : tsupport χ ⊆ M := by
    change closure (Function.support χ) ⊆ M
    rw [hSupp]
    exact closure_minimal interior_subset hM.isClosed
  refine ⟨χ,hχ,hM.of_isClosed_subset (isClosed_tsupport χ) hSub,hSub.trans hMO,?_⟩
  intro r hr
  exact (isOpen_interior.eventually_mem (hKL (mem_image_of_mem i hr))).mono fun q hq =>
    (hOne q).mp (interior_subset hq)

private theorem stationLift_residual {V Z Y W : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hV : V =ᶠ[𝓝 p] Z) (hY : Y =ᶠ[𝓝 p] W) :
    stationWaveResidual V Y =ᶠ[𝓝 p] stationWaveResidual Z W := by
  filter_upwards [hV,eventually_eventuallyEq_nhds.mpr hY] with q hv hq
  have hr : Tendsto (fun r : ℝ => (q.1,r)) (𝓝 q.2) (𝓝 q) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have ht : Tendsto (fun t : ℝ => (t,q.2)) (𝓝 q.1) (𝓝 q) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have he : angularSliceDeriv (angularSliceDeriv Y) q =
      angularSliceDeriv (angularSliceDeriv W) q := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero,Function.comp_def,angularSliceDeriv] using
      (hq.comp_tendsto ht).iteratedDeriv_eq 2
  have hd : radialSliceDeriv (radialSliceDeriv Y) q =
      radialSliceDeriv (radialSliceDeriv W) q := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero,Function.comp_def,radialSliceDeriv] using
      (hq.comp_tendsto hr).iteratedDeriv_eq 2
  rw [stationWaveResidual,stationWaveResidual,he,hd,hv,hq.eq_of_nhds]

private theorem stationLift_zero {V Y : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hY : Y =ᶠ[𝓝 p] 0) :
    stationWaveResidual V Y =ᶠ[𝓝 p] 0 := by
  refine (stationLift_residual (V := V) EventuallyEq.rfl hY).trans ?_
  exact Eventually.of_forall fun _ => by simp [stationWaveResidual,angularSliceDeriv,radialSliceDeriv]

/-- The future part of the residual of a compact lift is a smooth source
strictly inside the triangle. The germ condition includes the initial line. -/
private theorem stationLift_source {b : ℝ} {V Y : ℝ × ℝ → ℝ} {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hs : ∀ p ∈ K, 0 < p.2 ∧ p.1+p.2 < b)
    (hV : ∀ p ∈ K, ContDiffAt ℝ ∞ V p) (hY : ContDiff ℝ ∞ Y)
    (hoff : ∀ p ∉ K, Y =ᶠ[𝓝 p] 0)
    (hInit : ∀ r, stationWaveResidual V Y =ᶠ[𝓝 (0,r)] 0) :
    ∃ g, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧
      (∀ p ∈ tsupport g, 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 < b) ∧
      StationWaveAdvancedField 0 b V Y g := by
  let g (p : ℝ × ℝ) := if 0 < p.1 then stationWaveResidual V Y p else 0
  have hZero {p : ℝ × ℝ} (h : stationWaveResidual V Y =ᶠ[𝓝 p] 0) : g =ᶠ[𝓝 p] 0 := by
    filter_upwards [h] with q hq
    simp [g,hq]
  have hPast (p : ℝ × ℝ) (hp : p.1 ≤ 0) : g =ᶠ[𝓝 p] 0 := by
    rcases hp.eq_or_lt with ht | ht
    · exact hZero (by simpa only [← ht,Prod.eta] using hInit p.2)
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds ht)] with q hq
    exact ite_eq_right (not_lt.mpr (le_of_lt hq))
  have hSub : tsupport g ⊆ K := by
    intro p hp
    by_contra ha
    exact notMem_tsupport_iff_eventuallyEq.mpr (hZero (stationLift_zero (hoff p ha))) hp
  refine ⟨g,contDiff_iff_contDiffAt.mpr fun p => ?_,
    hK.of_isClosed_subset (isClosed_tsupport _) hSub,?_,?_,?_,?_⟩
  · by_cases h : p ∈ tsupport g
    · have ht : 0 < p.1 :=
        lt_of_not_ge fun hn => notMem_tsupport_iff_eventuallyEq.mpr (hPast p hn) h
      have hr := stationWaveResidual_regular 2 ((hV p (hSub h)).of_le (by simp))
        (hY.contDiffAt.of_le (by simp))
      apply (show ContDiffAt ℝ 2 (stationWaveResidual V Y) p by simpa using hr).congr_of_eventuallyEq
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds ht)] with q hq
      exact ite_eq_left hq
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp h)
  · intro p hp
    exact ⟨lt_of_not_ge fun hn => notMem_tsupport_iff_eventuallyEq.mpr (hPast p hn) hp,hs p (hSub hp)⟩
  · intro p ht _ _
    refine ⟨hY.contDiffAt.of_le (by simp),?_⟩
    rcases ht.eq_or_lt with he | he
    · change _ = if 0 < p.1 then _ else _
      rw [ite_eq_right he.ge.not_gt]
      simpa only [he,Prod.eta,Pi.zero_apply] using (hInit p.2).eq_of_nhds
    · exact (ite_eq_left he).symm
  · intro s _
    exact ⟨hY.contDiffAt.of_le (by simp),(hoff (s,0) (fun h => (hs _ h).1.false)).eq_of_nhds⟩
  · intro x _
    exact (hoff (b-x,x) (fun h => by simpa using (hs _ h).2)).eq_of_nhds

/-- Any two smooth annular slots on the initial cut have a homogeneous
forward field. Its literal trace is C¹ and vanishes at the tip and rim. -/
theorem StationWaveCone.annulus {b B : ℝ} {X : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}
    (h : StationWaveCone 0 b B X u v) (hb : 0 < b) (m : ModeIndex)
    {f p : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Ioo 0 b)
    (hp : ContDiff ℝ ∞ p) (ht : tsupport p ⊆ Ioo 0 b) :
    ∃ U : ℝ × ℝ → ℝ,
      StationWaveField b 0 0 (stationWavePotential id u v m) U (fun _ x => U (b-x,x)) ∧
      StationWaveEdge b (fun x => U (b-x,x)) ∧
      ∀ x ∈ Ioc 0 b, U (0,x) = f x ∧ stationWaveTime U 1 (0,x) = p x := by
  obtain ⟨Ω,ho,hΩ,hu,hv⟩ := h.patch
  let V := stationWavePotential id u v m
  let O := Ω ∩ {q : ℝ × ℝ | 0 < q.2 ∧ q.1+q.2 < b}
  have hO : IsOpen O := ho.inter ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  let K := tsupport f ∪ tsupport p
  have hK : K ⊆ Ioo 0 b := union_subset hs ht
  have hc : IsCompact K := isCompact_Icc.of_isClosed_subset
    ((isClosed_tsupport f).union (isClosed_tsupport p)) (hK.trans Ioo_subset_Icc_self)
  have hk (r : ℝ) (hr : r ∈ K) : ((0:ℝ),r) ∈ O := by
    obtain ⟨hl,hr'⟩ := hK hr
    have htop : 0+r < b := by rwa [zero_add]
    exact ⟨hΩ _ le_rfl htop.le hl.le,hl,htop⟩
  obtain ⟨χ,hχ,hcχ,hsub,hOne⟩ := stationLift_cutoff hO hc hk
  have hV (q : ℝ × ℝ) (hq : q ∈ tsupport χ) : ContDiffAt ℝ ∞ V q := by
    have hn := ho.mem_nhds (hsub hq).1
    have hd : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => y.2^2) q := contDiffAt_snd.pow 2
    exact ((contDiffAt_const.mul (contDiffAt_const.add (hd.mul (hu.contDiffAt hn)))).div
      hd (pow_ne_zero 2 (hsub hq).2.1.ne')).add (hv.contDiffAt hn)
  have hOff (q : ℝ × ℝ) (hq : q ∉ tsupport χ) (A : ℝ × ℝ → ℝ) : χ * A =ᶠ[𝓝 q] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hq] with y hy
    simp [hy]
  have hExt : ContDiff ℝ ∞ (χ * V) := by
    apply contDiff_iff_contDiffAt.mpr
    intro q
    by_cases hq : q ∈ tsupport χ
    · exact hχ.contDiffAt.mul (hV q hq)
    · exact contDiffAt_const.congr_of_eventuallyEq (hOff q hq V)
  obtain ⟨W,hW,heq,hData⟩ := stationLift_cauchy hExt hf.neg hp.neg
  let Y := χ * W
  have hNear (r : ℝ) : Y =ᶠ[𝓝 (0,r)] W ∧ stationWaveResidual V Y =ᶠ[𝓝 (0,r)] 0 := by
    by_cases hr : r ∈ K
    · have hEq (A : ℝ × ℝ → ℝ) : χ * A =ᶠ[𝓝 (0,r)] A := by
        filter_upwards [hOne r hr] with z hz
        simp [hz]
      exact ⟨hEq W,(stationLift_residual (hEq V).symm (hEq W)).trans
        (Eventually.of_forall heq)⟩
    · have hZero : W =ᶠ[𝓝 (0,r)] 0 := by
        apply (hData r).2.2
        · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
            (show r ∉ tsupport f from fun hx => hr (Or.inl hx))] with y hy
          simp [hy]
        · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
            (show r ∉ tsupport p from fun hx => hr (Or.inr hx))] with y hy
          simp [hy]
      have hY : Y =ᶠ[𝓝 (0,r)] 0 := by
        filter_upwards [hZero] with z hz
        simp [Y,hz]
      exact ⟨hY.trans hZero.symm,stationLift_zero hY⟩
  obtain ⟨g,hg,hgc,hgs,hAdv⟩ := stationLift_source hcχ (fun _ hq => (hsub hq).2)
    hV (hχ.mul hW) (fun q hq => hOff q hq W) (fun r => (hNear r).2)
  obtain ⟨U,k,hU,hSlot,_,_,hEnd⟩ := stationWaveCausal (Y := Y) hb ho hΩ hu hv hg hgc hgs hAdv
  let l := fun x => U (b-x,x)
  have hField : StationWaveField b 0 0 V U (fun _ => l) := by
    refine ⟨hU.regular,hU.equation,hU.axis,?_⟩
    intro x _ j hj
    rw [Nat.eq_zero_of_le_zero hj,stationWaveTime_zero]
  have hTrace (x : ℝ) (hx : x ∈ Icc 0 b) : ContDiffAt ℝ 1 l x := by
    have hLine : ContDiff ℝ 1 (fun r : ℝ => (b-r,r)) :=
      (contDiff_const.sub contDiff_id).prodMk contDiff_id
    apply ContDiffAt.comp x _ hLine.contDiffAt
    rcases hx.1.eq_or_lt with hx₀ | hx₀
    · rw [← hx₀,sub_zero]
      simpa only [stationWaveTime_zero] using (hU.axis b ⟨hb.le,le_rfl⟩ 0 le_rfl).1
    · exact (hU.regular (b-x,x) (sub_nonneg.mpr hx.2) (by simp) hx₀).of_le (by norm_num)
  refine ⟨U,hField,⟨hTrace,?_,?_⟩,?_⟩
  · simpa only [sub_zero,stationWaveTime_zero] using (hU.axis b ⟨hb.le,le_rfl⟩ 0 le_rfl).2
  · have he := hU.trace b ⟨hb,by simp⟩ 0 le_rfl
    rw [stationWaveTime_zero] at he
    exact he.trans (by simpa only [sub_zero] using hEnd)
  · intro x hx
    obtain ⟨hval,hder⟩ := hSlot x (by rwa [sub_zero])
    obtain ⟨h₁,h₂,_⟩ := hData x
    rw [(hNear x).1.eq_of_nhds,h₁,neg_neg] at hval
    rw [probePath_time_congr 1 (hNear x).1,h₂,neg_neg] at hder
    exact ⟨hval,hder⟩

end QG.Scalar.Measurements.Stations
