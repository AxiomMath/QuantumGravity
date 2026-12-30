import QG.Scalar.Measurements.Survey.Rim.PilotRimSiteDates
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPlacementScheduled

/-! Uniform stationary rim placement on the original predicted and actual diamonds. -/

noncomputable section
open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open Canonical Canonical.Stations Canonical.PilotSettings Canonical.StationSources QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel.Stations (frequency probeShape)
open private exists_unit_tangent from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingLaunch
open private SeedPilotAnnulus.face_futureGap from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPlacementScheduled

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {H : Harmonics}
  {B : SeedBox e hχ b τ center}

theorem SeedPilotAnnulus.face_displacement (J : SeedPilotAnnulus B)
    {θ : Param} (hθ : θ ∈ closedBall center B.r) {t : ℝ} (ht : t ∈ Icc 0 J.T) :
    |(B.F θ).radius t - b| ≤ (2*J.M)*t := by
  let j := J.charts θ hθ
  have hEq := J.charts_eq θ hθ
  obtain ⟨hT,hlo,hhi,_,hM,hR,hv,hV⟩ := hEq
  change j.lo = J.lo at hlo
  change j.hi = J.hi at hhi
  change j.M = J.M at hM
  change j.R = (B.F θ).radius at hR
  change j.v = _ at hv
  change j.V = _ at hV
  have hs (s : ℝ) (hs : s ∈ Icc 0 t) : s ∈ Icc 0 j.T :=
    ⟨hs.1,hs.2.trans (hT.symm ▸ ht.2)⟩
  have hBound (s : ℝ) (hs' : s ∈ Ico 0 t) :
      ‖-(j.v s (j.R s) + j.V s (j.R s))‖ ≤ 2*J.M := by
    have hTime : s ∈ Icc (-J.T) J.T :=
      ⟨(neg_nonpos.mpr J.posTime.le).trans hs'.1,hs'.2.le.trans ht.2⟩
    have hAnn := J.faceRadius θ hθ s hTime
    have hInside : j.R s ∈ Ioo j.lo j.hi := by
      simpa only [hR,hlo,hhi] using hAnn
    have hSpeed := j.speed s (hs s (Ico_subset_Icc_self hs')) _ hInside
    have hShift : |j.V s (j.R s)| ≤ |j.v s (j.R s)| := by
      rw [hV,hv,hR]
      exact (J.shift θ hθ s hTime _ (Ioo_subset_Icc_self hAnn)).le.trans (le_abs_self _)
    rw [Real.norm_eq_abs, abs_neg, two_mul, ← hM]
    exact (abs_add_le _ _).trans (add_le_add hSpeed (hShift.trans hSpeed))
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs' => (j.face_ode s (hs s hs')).hasDerivWithinAt) hBound
    t (show t ∈ Icc 0 t from ⟨ht.1,le_rfl⟩)
  simpa only [Real.norm_eq_abs,j.initial_face,hR,sub_zero] using h

private theorem rim_fits_mono {z : Label} {G : Canonical.Null.Diamond e b z} {U : Set Four}
    {O : Disk} {width : ℝ} {dates : Set ℝ} {Y Y' : Set Space3} (hY : Y' ⊆ Y)
    (h : StationPlacement.fits G U (Ioc 0 G.rim) O width dates (fun _ => Y)) :
    StationPlacement.fits G U (Ioc 0 G.rim) O width dates (fun _ => Y') := by
  obtain ⟨ε,hε,hFit⟩ := h
  exact ⟨ε,hε,fun t ht => ⟨(hFit t ht).1,hY.trans (hFit t ht).2⟩⟩

/-- Both stationary commands use a fixed ball at the center of each disk.
The full support fits uniformly for all members of the closed prior. -/
theorem SeedPilotAnnulus.eventually_rimSite (J : SeedPilotAnnulus B) (hτ : 0 < τ)
    {C₀ : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C₀)
    {I : Band} (hI : I.B ≤ 7*b/8) (D : Design) (κ : Fin 6 → ℝ) (hκ : ∀ i, 0 < κ i) :
    let P := B.prior hτ V I hI
    ∀ᶠ N : ℕ in atTop, 0 < N ∧
      ∀ {t₀ C : ℝ}, (t₀ ≤ J.T/2) → (3*D.depth ≤ C*b) →
      ∀ (A : PilotChosenSchedule D κ N t₀ C) (disk : Fin 5) (i : Fin 6), i.val < 2 →
      let y := (b - D.depth/N) • (P.disks disk).center
      let K := κ i * frequency N i
      let Y := closedBall y (D.depth/(8*N))
      ∃ p : Space3, ‖p‖ = K ∧ ⟪y,p⟫_ℝ = 0 ∧
        J.lo < ‖y‖ ∧ ‖y‖ < b ∧ b - ‖y‖ ≤ C/N ∧
        StationPlacement.direction y ∈ (P.disks disk).region ∧ Y ⊆ ball y (C/N) ∧
        ∀ {h₀ : ℝ → ℝ}, probeShape h₀ → ∀ (f : TT), tensorSite f ⊆ Y →
          let d := pilotChosenRimDuration D N i K
          let dates := tsupport (fun t => h₀ ((t-A.start i)/d)/d)
          ∀ β : P.box,
            StationPlacement.fits (P.D β.val) (P.D β.val).domain (Ioc 0 (P.D β.val).rim)
              (P.disks disk) (C*b/N) dates (fun _ => tensorSite f) ∧
            StationPlacement.fits (P.D β.val) P.collar (Ioc 0 (P.D β.val).rim)
              (P.disks disk) (C*b/N) dates (fun _ => tensorSite f) := by
  intro P
  have hM : 0 ≤ J.M := by
    have h : center ∈ closedBall center B.r := mem_closedBall_self B.positive.1.le
    have hEq := (J.charts_eq center h).2.2.2.2.1
    exact hEq ▸ (J.charts center h).speed_nonneg
  obtain ⟨δ,hδ,hGap⟩ := SeedPilotAnnulus.face_futureGap J
  have hDepth : Tendsto (fun N : ℕ => D.depth / N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul D.depth
  have hSmall : 0 < min (b-J.lo) (min (δ/2) (J.lo/2)) :=
    lt_min (sub_pos.mpr J.rim.1) (lt_min (half_pos hδ) (half_pos J.posRadius))
  filter_upwards [eventually_pilotRim_stop_le D κ hκ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM)
    (div_pos D.depthPositive (by norm_num : 0 < (8:ℝ))), hDepth.eventually_lt_const hSmall]
    with N hStops hSmallN
  refine ⟨hStops.1,?_⟩
  intro t₀ C ht₀ hWidth A disk i hi y K Y
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hStops.1
  let a := D.depth / (N : ℝ)
  let η := D.depth / (8*(N : ℝ))
  have ha : 0 < a := div_pos D.depthPositive hn
  have hη : η = a/8 := by dsimp only [η,a]; ring
  have hLeft := hSmallN.trans_le (min_le_left _ _)
  have hInner := hSmallN.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hAngular := hSmallN.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hr : J.lo < b - a := by linarith only [hLeft]
  have hrPos : 0 < b - a := J.posRadius.trans hr
  have hyr : ‖y‖ = b - a := by
    dsimp only [y,a]
    rw [norm_smul,Real.norm_of_nonneg hrPos.le,(P.disks disk).unit,mul_one]
  have hyDir : StationPlacement.direction y = (P.disks disk).center := by
    rw [StationPlacement.direction,hyr]
    change (b-a)⁻¹ • ((b-a) • (P.disks disk).center) = _
    rw [smul_smul,inv_mul_cancel₀ hrPos.ne',one_smul]
  have hDsk : ball (StationPlacement.direction y) ((P.disks disk).radius/2) ⊆
      (P.disks disk).region := by
    rw [hyDir,Disk.region]
    exact ball_subset_ball (half_lt_self (P.disks disk).small.1).le
  have hK : 0 < K := by
    dsimp only [K]
    simp only [frequency,hi,↓reduceIte]
    exact mul_pos (hκ i) (Real.rpow_pos_of_pos hn _)
  obtain ⟨u,hu,hnu⟩ := exists_unit_tangent (P.disks disk).unit
  have hLocalWidth : a ≤ C/N :=
    div_le_div_of_nonneg_right A.depth.2 hn.le
  refine ⟨K • u,by rw [norm_smul,Real.norm_of_nonneg hK.le,hu,mul_one],?_,
    hyr.symm ▸ hr,by rw [hyr]; linarith,by rw [hyr]; linarith only [hLocalWidth],
    hyDir.symm ▸ mem_ball_self (P.disks disk).small.1,?_,?_⟩
  · change ⟪(b-a) • (P.disks disk).center, K • u⟫_ℝ = 0
    rw [real_inner_smul_left,real_inner_smul_right,hnu,mul_zero,mul_zero]
  · apply closedBall_subset_ball
    change η < C/N
    rw [hη]
    exact (by linarith only [ha] : a/8 < a).trans_le hLocalWidth
  intro h₀ h f hTensor d dates β
  have hDate (t : ℝ) (ht : t ∈ dates) : t ∈ Ioo 0 t₀ := by
    have hRange := A.rim_support_subset hi h ht
    exact ⟨(A.ready_pos.trans (A.ready_lt_start i)).trans_le hRange.1,
      hRange.2.trans_lt ((A.stop_lt_finish i).trans A.finish_lt)⟩
  have hHalf (t : ℝ) (ht : t ∈ dates) : t ∈ Icc 0 (J.T/2) :=
    ⟨(hDate t ht).1.le,(hDate t ht).2.le.trans ht₀⟩
  have hFace (t : ℝ) (ht : t ∈ dates) : |(B.F β.val).radius t - b| ≤ η := by
    have hMove := J.face_displacement β.property
      (Icc_subset_Icc_right (half_lt_self J.posTime).le (hHalf t ht))
    have hStop := hStops.2 A i hi
    rw [div_div] at hStop
    have hRate : (2*J.M)*A.stop i ≤ η := by simpa only [η,mul_comm (N : ℝ) 8] using hStop
    exact hMove.trans ((mul_le_mul_of_nonneg_left (A.rim_support_subset hi h ht).2
      (mul_nonneg (by norm_num) hM)).trans hRate)
  have hDomain : dates ×ˢ Y ⊆ (B.D β.val).domain := by
    rintro ⟨t,q⟩ ⟨ht,hq⟩
    have hPt := abs_le.mp (show |‖q‖ - ‖y‖| ≤ η from
      (by simpa only [Real.dist_eq] using (dist_norm_norm_le q y).trans hq))
    have hErr := abs_le.mp (hFace t ht)
    have hGap' := hGap β.val β.property t (hHalf t ht)
    refine J.domain_of_radial (u := 3*J.T/4) β.property (by linarith [J.posTime])
      ⟨(hDate t ht).1,(hHalf t ht).2.trans_lt (by linarith [J.posTime])⟩ ?_
    rw [hyr] at hPt
    constructor <;> linarith only [hPt.1,hPt.2,hErr.1,hErr.2,hGap',hη,ha,hInner]
  have hTime : dates ⊆ Ico 0 (B.F β.val).time ∩ (B.D β.val).slab := by
    intro t ht
    have ht' := hDate t ht
    have hT := (half_lt_self J.posTime).trans J.cap
    refine ⟨⟨ht'.1.le,?_⟩,?_⟩
    · rw [B.cap.2]
      exact (ht'.2.trans_le ht₀).trans (hT.trans_le (min_le_left _ _))
    · rw [B.slab]
      exact ⟨(neg_lt_zero.mpr hτ).trans ht'.1,
        (ht'.2.trans_le ht₀).trans
          ((hT.trans_le (min_le_right _ _)).trans (half_lt_self hτ))⟩
  have hCompact : IsCompact dates := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (A.rim_support_subset hi h)
  have hAngleBound : 2 * η / J.lo < (P.disks disk).radius/2 := by
    change _ < (1/4 : ℝ)/2
    apply (div_lt_iff₀ J.posRadius).mpr
    linarith only [hη,hAngular]
  have hWidth' : 3*D.depth/N ≤ C*b/N := div_le_div_of_nonneg_right hWidth hn.le
  have hRad (t : ℝ) (ht : t ∈ dates) :
      J.lo ≤ ‖y‖ ∧ D.depth/(2*N) ≤ b - ‖y‖ ∧ b - ‖y‖ ≤ 2*D.depth/N ∧
      ball (StationPlacement.direction y) ((P.disks disk).radius/2) ⊆ (P.disks disk).region := by
    refine ⟨(hyr.symm ▸ hr).le,?_,?_,hDsk⟩
    · rw [hyr, show D.depth/(2*(N:ℝ)) = a/2 by dsimp [a]; ring]
      linarith
    · rw [hyr, show 2*D.depth/(N:ℝ) = 2*a by dsimp [a]; ring]
      linarith
  have hFit := (pilotGrazingEndpoint_fits (B.F β.val) (P.disks disk) hCompact
    (isCompact_closedBall y η) hTime hDomain hStops.1 D.depthPositive
    (show η < J.lo by linarith only [hη,hAngular,J.posRadius]) hAngleBound hWidth'
    (R := fun _ => b) (y := fun _ => y) hRad hFace (fun _ _ _ hq => hq)).2
  have hActual := rim_fits_mono hTensor hFit
  exact ⟨hActual,pilotGrazing_fit_collar β disk hActual⟩

end QG.Scalar.Measurements.Stations
