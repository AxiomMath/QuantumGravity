import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayCoefficients
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPlacementBounds

/-! One signed radial chart and common comparison constants on the closed seed box. -/

noncomputable section
open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.Stations QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open Geometry.Dirichlet (StationaryEnergy)
open QG.Scalar.Laboratory.PilotGrazingAmbient (seedLabel_spec)
open QG.Scalar.Laboratory.PilotGrazingNewtonMargin (rimSeed_radialDateJet)
open private uprightCone from QG.Scalar.Measurements.Survey.Apparatus.PilotBondiChart

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {H : Harmonics}

structure SeedPilotAnnulus (B : SeedBox e hχ b τ center) where
  T : ℝ
  lo : ℝ
  hi : ℝ
  A : ℝ
  M : ℝ
  posTime : 0 < T
  cap : T < min B.T (τ/2)
  posRadius : 0 < lo
  rim : b ∈ Ioo lo hi
  shift : ∀ θ ∈ closedBall center B.r, ∀ t ∈ Icc (-T) T, ∀ r ∈ Icc lo hi,
    |(B.A θ).shift (t,r)| < (B.A θ).lightSpeed (t,r)
  faceRadius : ∀ θ ∈ closedBall center B.r, ∀ t ∈ Icc (-T) T, (B.F θ).radius t ∈ Ioo lo hi
  charts : ∀ θ ∈ closedBall center B.r, PilotGrazingChart (B.D θ)
  charts_eq : ∀ θ (hθ : θ ∈ closedBall center B.r), let J := charts θ hθ
    J.T = T ∧ J.lo = lo ∧ J.hi = hi ∧ J.A = A ∧ J.M = M ∧ J.R = (B.F θ).radius ∧
      J.v = (fun t r => (B.A θ).lightSpeed (t,r)) ∧ J.V = (fun t r => (B.A θ).shift (t,r))

theorem SeedBox.pilot_annulus (B : SeedBox e hχ b τ center) (hτ : 0 < τ)
    {C : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C)
    {I : Band} (hI : I.B ≤ 7*b/8)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) :
    Nonempty (SeedPilotAnnulus B) := by
  let X := closedBall center B.r
  let U := (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ (Ioo (-τ) τ ×ˢ Ioi (0 : ℝ))
  let v (q : Param × Param) := (B.A q.1).lightSpeed q.2
  let s (q : Param × Param) := (B.A q.1).shift q.2
  let R (p : Param × ℝ) := (B.F p.1).radius p.2
  have hX : IsCompact X := isCompact_closedBall _ _
  have hU : IsOpen U :=
    (B.opened.inter (isOpen_lt continuous_const continuous_fst)).prod (isOpen_Ioo.prod isOpen_Ioi)
  obtain ⟨hv,hs⟩ := B.pilot_radial_contDiffOn hτ V hI E hLift hRadius
  have hs' : ContDiffOn ℝ ∞ s U := hs
  have hv' : ContDiffOn ℝ ∞ v U := hv
  obtain ⟨O,hO,hSum,hStart⟩ := B.speeds
  let W := U ∩ O ∩ {q | |s q| < v q}
  have hW : IsOpen W := isOpen_iff_mem_nhds.mpr (by
    intro q hq
    have hLocal := hU.mem_nhds hq.1.1
    have hStrict := (hs'.continuousOn.continuousAt hLocal).abs.eventually_lt
      (hv'.continuousOn.continuousAt hLocal) hq.2
    have hU' : ∀ᶠ p in 𝓝 q, p ∈ U := hLocal
    have hO' : ∀ᶠ p in 𝓝 q, p ∈ O := hO.mem_nhds hq.1.2
    exact (hU'.and hO').and hStrict)
  have hPortal (θ : Param) (hθ : θ ∈ X) : (θ,(0,b)) ∈ W := by
    have hA := (B.A θ).rim_mem
    have hSeed : Seed c χ θ (B.z θ) := B.label θ (B.covers hθ) ▸ seedLabel_spec c χ θ
    have hs0 := (rimSeed_radialDateJet hSeed (B.A θ) B.spans.1 hA).1
    refine ⟨⟨⟨⟨B.covers hθ,B.pilot_positive hθ⟩,⟨neg_lt_zero.mpr hτ,hτ⟩,B.spans.1⟩,hStart θ hθ⟩,?_⟩
    change |(B.A θ).shift (0,b)| < (B.A θ).lightSpeed (0,b)
    rw [hs0,abs_zero]
    exact div_pos ((B.A θ).lapse_pos _ hA) (pow_pos ((B.A θ).ψ_pos _ hA) _)
  obtain ⟨ε,hε,hWbox⟩ := pilotCompact_sectionBox hX hW (0,b) hPortal
  let a := min (ε/2) (b/2)
  have ha : 0 < a := lt_min (half_pos hε) (half_pos B.spans.1)
  have haε : a ≤ ε := (min_le_left _ _).trans (half_lt_self hε).le
  have hab : a < b := (min_le_right _ _).trans_lt (half_lt_self B.spans.1)
  let U_R := (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ ball (0 : ℝ) B.T
  let W_R := U_R ∩ R ⁻¹' ball b a
  have hUR : IsOpen U_R :=
    (B.opened.inter (isOpen_lt continuous_const continuous_fst)).prod isOpen_ball
  have hWR : IsOpen W_R := B.radius.continuousOn.isOpen_inter_preimage hUR isOpen_ball
  obtain ⟨δ,hδ,hFaceBox⟩ := pilotCompact_sectionBox hX hWR (0 : ℝ) (fun θ hθ =>
    ⟨⟨⟨B.covers hθ,B.pilot_positive hθ⟩,mem_ball_self B.cap.1⟩,
      by change (B.F θ).radius 0 ∈ ball b a; rw [(B.F θ).initial_radius]; exact mem_ball_self ha⟩)
  let T := min (a/2) (min δ (min B.T (τ/2) / 2))
  have hCap : 0 < min B.T (τ/2) := lt_min B.cap.1 (half_pos hτ)
  have hT : 0 < T := lt_min (half_pos ha) (lt_min hδ (half_pos hCap))
  have hTcap : T < min B.T (τ/2) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hCap)
  let lo := b-a
  let hi := b+a
  let Q := X ×ˢ (Icc (-T) T ×ˢ Icc lo hi)
  have hQ : IsCompact Q := hX.prod (isCompact_Icc.prod isCompact_Icc)
  have hQC : Convex ℝ Q := (convex_closedBall _ _).prod
    ((convex_Icc _ _).prod (convex_Icc _ _))
  have hQW : Q ⊆ W := by
    rintro ⟨θ,t,r⟩ ⟨hθ,ht,hr⟩
    apply hWbox
    refine ⟨hθ,?_⟩
    rw [mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq,sub_zero,abs_le,abs_le]
    have hTa : T ≤ a := (min_le_left _ _).trans (half_lt_self ha).le
    exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,
      ⟨by dsimp [lo] at hr; linarith [hr.1],by dsimp [hi] at hr; linarith [hr.2]⟩⟩
  have hFace (θ : Param) (hθ : θ ∈ X) (t : ℝ) (ht : t ∈ Icc (-T) T) :
      (B.F θ).radius t ∈ Ioo lo hi := by
    have htδ : T ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
    have h := (hFaceBox (show (θ,t) ∈ X ×ˢ closedBall 0 δ from ⟨hθ,by
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le]
      exact ⟨by linarith [ht.1],ht.2.trans htδ⟩⟩)).2
    change (B.F θ).radius t ∈ ball b a at h
    rw [mem_ball, Real.dist_eq, abs_lt] at h
    exact ⟨by dsimp [lo]; linarith [h.1],by dsimp [hi]; linarith [h.2]⟩
  obtain ⟨L,hL⟩ := pilotCompact_lipschitzOnWith hQ hQC hO
    (fun _ hp => (hQW hp).1.2) (hSum.of_le (by norm_num))
  obtain ⟨M,hM⟩ := hQ.bddAbove_image (hv'.continuousOn.abs.mono
    (fun q hq => (hQW hq).1.1))
  have hDates (θ : Param) (t : ℝ) (ht : t ∈ Icc 0 T) : t ∈ Ioo (-(B.F θ).time) (B.F θ).time := by
    rw [B.cap.2]
    exact ⟨(neg_lt_zero.mpr B.cap.1).trans_le ht.1,
      ht.2.trans_lt (hTcap.trans_le (min_le_left _ _))⟩
  have hPlus (t : ℝ) (ht : t ∈ Icc 0 T) : t ∈ Icc (-T) T :=
    ⟨(neg_nonpos.mpr hT.le).trans ht.1,ht.2⟩
  have hDateSlab (t : ℝ) (ht : t ∈ Icc 0 T) : t ∈ Ioo (-τ) τ :=
    ⟨(neg_lt_zero.mpr hτ).trans_le ht.1,
      ht.2.trans_lt ((hTcap.trans_le (min_le_right _ _)).trans (half_lt_self hτ))⟩
  let chart (θ : Param) (hθ : θ ∈ X) : PilotGrazingChart (B.D θ) :=
    { T := T
      lo := lo
      hi := hi
      A := L
      M := max 0 M
      v := fun t r => (B.A θ).lightSpeed (t,r)
      V := fun t r => (B.A θ).shift (t,r)
      R := (B.F θ).radius
      time_pos := hT
      radius_pos := sub_pos.mpr hab
      lip_nonneg := L.coe_nonneg
      speed_nonneg := le_max_left _ _
      initial_face := (B.F θ).initial_radius
      face := fun t ht => ⟨(B.F θ).parameter t,
        (B.F θ).original_face t ⟨ht.1,(hDates θ t ht).2⟩,(B.F θ).graph t (hDates θ t ht)⟩
      face_ode := fun t ht => (B.F θ).deriv_radius t (hDates θ t ht)
      radial_symbol := fun t ht y hy p =>
        uprightCone (B.A θ) (by rw [B.pilot_region]; exact ⟨hDateSlab t ht,mem_univ _⟩)
          ((sub_pos.mpr hab).trans hy.1)
      radial_smooth := by
        intro t ht r _
        have hRegion : (t,r) ∈ (B.A θ).region := by
          rw [B.pilot_region]
          exact ⟨hDateSlab t ht,mem_univ _⟩
        have hNear := (B.A θ).open_region.mem_nhds hRegion
        have hPair : ContDiffAt ℝ 2 (fun r : ℝ => (t,r)) r := by fun_prop
        exact ⟨(((B.A θ).lightSpeed_smooth.contDiffAt hNear).comp r hPair).differentiableAt (by norm_num),
          (((B.A θ).shift_smooth.contDiffAt hNear).comp r hPair).differentiableAt (by norm_num)⟩
      speed := fun t ht r hr => (hM ⟨(θ,t,r),⟨hθ,hPlus t ht,Ioo_subset_Icc_self hr⟩,rfl⟩).trans
        (le_max_right _ _)
      inward_lip := by
        intro t ht r hr
        have h := hL.dist_le_mul (θ,t,r) ⟨hθ,hPlus t ht,Ioo_subset_Icc_self hr⟩
          (θ,t,(B.F θ).radius t) ⟨hθ,hPlus t ht,Ioo_subset_Icc_self (hFace θ hθ t (hPlus t ht))⟩
        simp only [Prod.dist_eq,dist_self,Real.dist_eq] at h
        have hm : max 0 |r - (B.F θ).radius t| = |r - (B.F θ).radius t| :=
          max_eq_right (abs_nonneg _)
        rw [hm,hm] at h
        rw [abs_sub_comm ((B.F θ).radius t) r]
        exact h }
  refine ⟨⟨T,lo,hi,L,max 0 M,hT,hTcap,sub_pos.mpr hab,
    ⟨by dsimp [lo]; linarith,by dsimp [hi]; linarith⟩,?_,hFace,chart,?_⟩⟩
  · intro θ hθ t ht r hr
    exact (hQW (show (θ,t,r) ∈ Q from ⟨hθ,ht,hr⟩)).2
  · intro θ hθ
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end QG.Scalar.Measurements.Stations
