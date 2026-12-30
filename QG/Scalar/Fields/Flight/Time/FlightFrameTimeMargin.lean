import QG.Scalar.Fields.Flight.Time.FlightFrameTimeCausal
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeLight
import QG.Scalar.Measurements.Stations.Optics.StationOpticalData
import QG.Scalar.Fields.Flight.Corrections.FlightFrameSeparableJet

/-! Uniform signed phase and time margins on the outer optical rectangle. -/

noncomputable section

open Set Metric
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Geometry QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

local notation "OpticalPoint" => Param × QuotientPoint
local notation "PhasePoint" => OpticalPoint × Space3 × Space3

theorem flight_frame_time_margin {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap : ℝ} {center : Param}
    {B : SeedBox e hχ b τ center} {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint}
    (F : EinsteinFlow c) (A : StationOpticalPair B (2*b) ε cap O Q)
    (hFlow : e.flow = F.flow) (hLift : e.lift = F.base.lift)
    {I : Set (Param × ℝ)} (hSub : closedBall center B.r ×ˢ Ioo (-τ) τ ⊆ I)
    (hF : FlightFrameDegree I 1 (flightFrameFrequency F χ) (fun k => (‖k‖:ℂ))) :
    ∃ δ > (0:ℝ), ∀ θ ∈ closedBall center B.r, ∀ s ∈ Icc 0 b, ∀ r ∈ Icc 0 (2*b),
      let f := fun q => Q (θ,q)
      let t := fderiv ℝ f (s,r) (1,0)
      let y := f (s,r)
      δ ≤ t.1 ∧ ∀ a : Space3, ‖a‖ = 1 → ∀ k : Space3, 1/2 ≤ ‖k‖ → ‖k‖ ≤ 2 →
        δ ≤ t.1 * (flightFrameFrequency F χ (θ,y.1) (y.2 • a) k).re - t.2 * ⟪a,k⟫_ℝ := by
  let K : Set OpticalPoint := closedBall center B.r ×ˢ (Icc 0 b ×ˢ Icc 0 (2*b))
  let U : Set OpticalPoint := O ×ˢ stationOpticalSquare ε
  let band := closedBall (0 : Space3) 2 ∩ {k | (1 / 2 : ℝ) ≤ ‖k‖}
  let D : Set PhasePoint := K ×ˢ sphere (0 : Space3) 1 ×ˢ band
  let v (q : OpticalPoint) := fderiv ℝ Q q (0,1,0)
  let read (p : PhasePoint) : (Param × ℝ) × Space3 × Space3 :=
    ((p.1.1,(Q p.1).1), (Q p.1).2 • p.2.1, p.2.2)
  let frequency (p : PhasePoint) := flightFrameFrequency F χ (read p).1 (read p).2.1 (read p).2.2
  let gap (p : PhasePoint) := (v p.1).1 * (frequency p).re - (v p.1).2 * ⟪p.2.1,p.2.2⟫_ℝ
  let margin (p : PhasePoint) := min (v p.1).1 (gap p)
  have hb : 0 < b := B.spans.1
  have hbε : 2*b < ε := by linarith only [hb, A.lengths.2]
  have hInterval (s : ℝ) (hs : s ∈ Icc 0 (2*b)) : s ∈ Ioo (-ε) ε :=
    ⟨by linarith only [hb, hbε, hs.1], hs.2.trans_lt hbε⟩
  have hKU : K ⊆ U := fun p hp =>
    ⟨A.covers hp.1, hInterval p.2.1 ⟨hp.2.1.1,by linarith only [hp.2.1.2,hb]⟩, hInterval p.2.2 hp.2.2⟩
  have hOpen : IsOpen U := A.patch.opened.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hDerivative (q : OpticalPoint) (hq : q ∈ K) :
      fderiv ℝ (fun p => Q (q.1,p)) q.2 (1,0) = v q := by
    let E : QuotientPoint →L[ℝ] OpticalPoint :=
      (0 : QuotientPoint →L[ℝ] Param).prod (ContinuousLinearMap.id ℝ QuotientPoint)
    have hE : HasFDerivAt (fun p : QuotientPoint => (q.1,p)) E q.2 :=
      (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
    have hQ := ((A.patch.smooth.contDiffAt (hOpen.mem_nhds (hKU hq))).differentiableAt
      (by simp)).hasFDerivAt
    exact DFunLike.congr_fun (hQ.comp q.2 hE).fderiv (1,0)
  have hPhysical (q : OpticalPoint) (hq : q ∈ K) :
      let α := singletonLapse e (B.z q.1) (Q q) / singletonPsi e (B.z q.1) (Q q)^2
      let β := singletonShift e (B.z q.1) (Q q)
      (Q q).1 ∈ Ioo (-τ) τ ∧ 0 < (v q).1 ∧ |(v q).2 + β * (v q).1| < α * (v q).1 := by
    have hSlice := A.patch.slice q.1 (A.covers hq.1)
    rw [← B.label q.1 (B.covers hq.1)] at hSlice
    obtain ⟨S⟩ := hSlice
    have hPoint : q.2 ∈ stationOpticalSquare ε := (hKU hq).2
    have hCausal := flight_frame_time_causal (B.spherical q.1).1 (B.slab q.1) S hPoint
    dsimp only at hCausal
    rw [hDerivative q hq] at hCausal
    exact ⟨S.date _ (S.image q.2 hPoint), hCausal⟩
  have hKNonzero (p : PhasePoint) (hp : p ∈ D) : 0 < ‖p.2.2‖ :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le hp.2.2.2
  have hPositive (p : PhasePoint) (hp : p ∈ D) : 0 < (v p.1).1 ∧ 0 < gap p := by
    obtain ⟨hDate, hTime, hCone⟩ := hPhysical p.1 hp.1
    let α := singletonLapse e (B.z p.1.1) (Q p.1) / singletonPsi e (B.z p.1.1) (Q p.1)^2
    let β := singletonShift e (B.z p.1.1) (Q p.1)
    let shifted := (v p.1).2 + β * (v p.1).1
    have ha : ‖p.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2.1
    have hInner : |⟪p.2.1,p.2.2⟫_ℝ| ≤ ‖p.2.2‖ := by
      simpa only [ha, one_mul] using abs_real_inner_le_norm p.2.1 p.2.2
    have hBound : shifted * ⟪p.2.1,p.2.2⟫_ℝ ≤ |shifted| * ‖p.2.2‖ := calc
      _ ≤ |shifted * ⟪p.2.1,p.2.2⟫_ℝ| := le_abs_self _
      _ = |shifted| * |⟪p.2.1,p.2.2⟫_ℝ| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hInner (abs_nonneg _)
    have hShifted : shifted * ⟪p.2.1,p.2.2⟫_ℝ < α * (v p.1).1 * ‖p.2.2‖ :=
      hBound.trans_lt (mul_lt_mul_of_pos_right hCone (hKNonzero p hp))
    have hLight : (frequency p).re = α * ‖p.2.2‖ - β * ⟪p.2.1,p.2.2⟫_ℝ := by
      change (flightFrameFrequency F χ (p.1.1,(Q p.1).1) ((Q p.1).2 • p.2.1) p.2.2).re = _
      rw [flight_frame_time_light F B hFlow hLift (B.covers hp.1.1) hDate (Q p.1).2 ha,
        Complex.ofReal_re]
    refine ⟨hTime, ?_⟩
    change 0 < (v p.1).1 * (frequency p).re - (v p.1).2 * ⟪p.2.1,p.2.2⟫_ℝ
    rw [hLight]
    convert sub_pos.mpr hShifted using 1
    dsimp only [shifted]
    ring
  have hV : ContinuousOn v K :=
    (((A.patch.smooth.fderiv_of_isOpen hOpen (m := 0) (by simp)).clm_apply
      contDiffOn_const).continuousOn).mono hKU
  have hVD : ContinuousOn (fun p : PhasePoint => v p.1) D :=
    hV.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hQD : ContinuousOn (fun p : PhasePoint => Q p.1) D :=
    A.patch.smooth.continuousOn.comp continuous_fst.continuousOn (fun _ hp => hKU hp.1)
  have hRead : ContinuousOn read D :=
    (continuous_fst.fst.continuousOn.prodMk hQD.fst).prodMk
      ((hQD.snd.smul continuous_snd.fst.continuousOn).prodMk continuous_snd.snd.continuousOn)
  have hFreq : ContinuousOn frequency D := hF.sep.smooth.1.continuousOn.comp hRead (by
    intro p hp
    exact ⟨hSub ⟨hp.1.1, (hPhysical p.1 hp.1).1⟩, mem_univ _, norm_pos_iff.mp (hKNonzero p hp)⟩)
  have hGap : ContinuousOn gap D :=
    (hVD.fst.mul (Complex.continuous_re.comp_continuousOn hFreq)).sub
      (hVD.snd.mul (continuous_snd.fst.continuousOn.inner continuous_snd.snd.continuousOn))
  have hMargin : ContinuousOn margin D := hVD.fst.inf hGap
  have hCompact : IsCompact D :=
    ((isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)).prod
      ((isCompact_sphere _ _).prod ((isCompact_closedBall _ _).inter_right
        (isClosed_le continuous_const continuous_norm)))
  let a₀ := axis 0
  have ha₀ : ‖a₀‖ = 1 := by simp [a₀, axis]
  have hSphere₀ : a₀ ∈ sphere (0 : Space3) 1 := mem_sphere_zero_iff_norm.mpr ha₀
  have hBand₀ : a₀ ∈ band := ⟨mem_closedBall_zero_iff.mpr (by rw [ha₀]; norm_num),
    by change 1 / 2 ≤ ‖a₀‖; rw [ha₀]; norm_num⟩
  have hNonempty : D.Nonempty :=
    ⟨((center,0,0),a₀,a₀), ⟨mem_closedBall_self B.positive.1.le, ⟨le_rfl,hb.le⟩,
      ⟨le_rfl,by positivity⟩⟩, hSphere₀, hBand₀⟩
  obtain ⟨p₀, hp₀, hMin⟩ := hCompact.exists_isMinOn hNonempty hMargin
  refine ⟨margin p₀, lt_min (hPositive p₀ hp₀).1 (hPositive p₀ hp₀).2, ?_⟩
  intro θ hθ s hs r hr f t y
  let q : OpticalPoint := (θ,s,r)
  have hq : q ∈ K := ⟨hθ, hs, hr⟩
  have ht : t = v q := hDerivative q hq
  rw [ht]
  have hp : (q,a₀,a₀) ∈ D := ⟨hq, hSphere₀, hBand₀⟩
  refine ⟨(hMin hp).trans (min_le_left _ _), ?_⟩
  intro a ha k hk₁ hk₂
  have hp' : (q,a,k) ∈ D :=
    ⟨hq, mem_sphere_zero_iff_norm.mpr ha, mem_closedBall_zero_iff.mpr hk₂, hk₁⟩
  exact (hMin hp').trans (min_le_right _ _)

end QG.Scalar.Fields
