import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPlacementDomain
import QG.Scalar.Measurements.Survey.Rim.PilotChosenSchedule
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingEndpointGeometry

/-! Fixed endpoint banks on the predicted diamond and the actual prior collar. -/

noncomputable section
open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open Canonical Canonical.Stations Canonical.PilotSettings Canonical.StationSources QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {H : Harmonics}
  {B : SeedBox e hχ b τ center}

private theorem SeedPilotAnnulus.face_futureGap (J : SeedPilotAnnulus B) :
    ∃ δ > 0, ∀ θ ∈ closedBall center B.r, ∀ t ∈ Icc 0 (J.T/2),
      δ ≤ (B.F θ).radius t - (B.F θ).radius (3*J.T/4) := by
  let X := closedBall center B.r
  let φ (θ : Param) := (B.F θ).radius (J.T/2) - (B.F θ).radius (3*J.T/4)
  have hShort : J.T/2 ∈ Icc 0 J.T := ⟨(half_pos J.posTime).le,(half_lt_self J.posTime).le⟩
  have hLong : 3*J.T/4 ∈ Icc 0 J.T := ⟨by linarith [J.posTime],by linarith [J.posTime]⟩
  have hCont (t : ℝ) (ht : t ∈ Icc 0 J.T) :
      ContinuousOn (fun θ : Param => (B.F θ).radius t) X := by
    refine B.radius.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn ?_
    intro θ hθ
    refine ⟨⟨B.covers hθ,B.pilot_positive hθ⟩,?_⟩
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt (J.cap.trans_le (min_le_left _ _))
  obtain ⟨θ,hθ,hMin⟩ := (isCompact_closedBall center B.r).exists_isMinOn
    ⟨center,mem_closedBall_self B.positive.1.le⟩ ((hCont _ hShort).sub (hCont _ hLong))
  have hPos : 0 < φ θ := sub_pos.mpr (J.face_strictAnti hθ hShort hLong (by linarith [J.posTime]))
  refine ⟨φ θ,hPos,?_⟩
  intro β hβ t ht
  have h := (J.face_strictAnti hβ).antitoneOn (Icc_subset_Icc_right hShort.2 ht) hShort ht.2
  exact (hMin hβ).trans (sub_le_sub_right h _)

/-- Uniform parameter accuracy and short scheduled dates place both fixed
compact banks in the original predicted and actual causal domains. -/
theorem SeedPilotAnnulus.scheduled_endpointFits (J : SeedPilotAnnulus B)
    (hτ : 0 < τ)
    {C₀ : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C₀)
    {I : Band} (hI : I.B ≤ 7*b/8) (D : Design) :
    let P := B.prior hτ V I hI
    ∃ a > 0, ∀ᶠ N : ℕ in atTop,
      ∀ {κ : Fin 6 → ℝ} {t₀ C : ℝ}, t₀ ≤ J.T/2 → 3*D.depth ≤ C*b →
      ∀ (_A : PilotChosenSchedule D κ N t₀ C) (θ β : P.box) (disk : Fin 5),
      dist β.val θ.val ≤ a/N →
      ∀ (i : Fin 6), 2 ≤ i.val → ∀ (y : ℝ → Space3) (Y : Bool → Set Space3),
      (∀ side, IsCompact (Y side)) →
      (∀ t ∈ Icc 0 t₀, J.lo ≤ ‖y t‖ ∧
        D.depth/(2*N) ≤ (B.F θ.val).radius t - ‖y t‖ ∧
        (B.F θ.val).radius t - ‖y t‖ ≤ 2*D.depth/N ∧
        ball (StationPlacement.direction (y t)) ((P.disks disk).radius/2) ⊆ (P.disks disk).region) →
      ∀ side, let dates := bumpDates (D.endBump N i) (pilotChosenGrazingDate t₀ i side)
      (∀ t ∈ dates, ∀ q ∈ Y side, dist q (y t) ≤ D.depth/(8*N)) →
      StationPlacement.fits (P.D θ.val) (P.D θ.val).domain (Ioc 0 (P.D θ.val).rim)
        (P.disks disk) (C*b/N) dates (fun _ => Y side) ∧
      StationPlacement.fits (P.D β.val) (P.D β.val).domain (Ioc 0 (P.D β.val).rim)
        (P.disks disk) (C*b/N) dates (fun _ => Y side) ∧
      StationPlacement.fits (P.D β.val) P.collar (Ioc 0 (P.D β.val).rim)
        (P.disks disk) (C*b/N) dates (fun _ => Y side) := by
  intro P
  let X := closedBall center B.r ×ˢ Icc 0 (J.T/2)
  let U := (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ ball (0 : ℝ) B.T
  let R (q : Param × ℝ) := (B.F q.1).radius q.2
  have hU : IsOpen U :=
    (B.opened.inter (isOpen_lt continuous_const continuous_fst)).prod isOpen_ball
  have hHalf : J.T/2 < B.T := (half_lt_self J.posTime).trans
    (J.cap.trans_le (min_le_left _ _))
  have hIn : X ⊆ U := by
    rintro ⟨θ,t⟩ ⟨hθ,ht⟩
    refine ⟨⟨B.covers hθ,B.pilot_positive hθ⟩,?_⟩
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt hHalf
  obtain ⟨L,hL⟩ := pilotCompact_lipschitzOnWith
    ((isCompact_closedBall center B.r).prod isCompact_Icc)
    ((convex_closedBall center B.r).prod (convex_Icc _ _))
    hU hIn (B.radius.of_le (by simp))
  obtain ⟨a,ha,hErr⟩ := pilotGrazing_faceError (R := R) hL D.depthPositive
  obtain ⟨δ,hδ,hGap⟩ := J.face_futureGap
  let f := max (3*D.depth / δ) (max (D.depth/(8*J.lo)) (2 * D.depth / J.lo))
  have hBig : ∀ᶠ N : ℕ in atTop, max 1 f < (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  refine ⟨a,ha,hBig.mono ?_⟩
  intro N hN κ t₀ C ht₀ hWidth A θ β disk hPred i hi y Y hY hRay side dates hSupport
  have hn : 0 < (N : ℝ) := zero_lt_one.trans ((le_max_left _ _).trans_lt hN)
  have hNp : 0 < N := Nat.cast_pos.mp hn
  have hδN : 3 * D.depth / N < δ := (div_lt_iff₀ hn).mpr (by
    have h := (div_lt_iff₀ hδ).mp ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hN))
    nlinarith only [h])
  have hlo : D.depth / (8*N) < J.lo := by
    have h := (div_lt_iff₀ (by linarith [J.posRadius] : 0 < 8*J.lo)).mp
      ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hN)))
    exact (div_lt_iff₀ (by positivity : 0 < 8*(N:ℝ))).mpr (by nlinarith only [h])
  have hAng : 2 * (D.depth / (8*N)) / J.lo < (P.disks disk).radius / 2 := by
    change _ < (1/4 : ℝ) / 2
    have h := (div_lt_iff₀ J.posRadius).mp
      ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hN)))
    apply (div_lt_iff₀ J.posRadius).mpr
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 8*(N:ℝ))).mpr
    nlinarith only [h]
  have hDates (t : ℝ) (ht : t ∈ dates) : t ∈ Ioo 0 t₀ := by
    have hw := A.bumpInside i hi side ht
    exact ⟨A.ready_pos.trans ((A.ready_lt_start i).trans_le hw.1),
      hw.2.trans_lt ((A.stop_lt_finish i).trans A.finish_lt)⟩
  have hCompact : IsCompact dates := by
    have h := A.bumpInside i hi side
    exact isCompact_Icc.of_isClosed_subset isClosed_closure h
  have hDatesIn (γ : P.box) : dates ⊆ Ico 0 (B.F γ.val).time ∩ (B.D γ.val).slab := by
    intro t ht
    have ht' := hDates t ht
    refine ⟨⟨ht'.1.le,?_⟩,(P.future.2 γ.val γ.property) ⟨ht'.1.le,?_⟩⟩
    · rw [B.cap.2]
      exact (ht'.2.trans_le ht₀).trans hHalf
    · exact (ht'.2.trans_le ht₀).le.trans ((half_lt_self J.posTime).trans
        (J.cap.trans_le (min_le_right _ _))).le
  have fit (γ : P.box) (hFace : ∀ t ∈ dates,
      |(B.F γ.val).radius t - (B.F θ.val).radius t| ≤ D.depth/(8*N)) :
      StationPlacement.fits (P.D γ.val) (P.D γ.val).domain (Ioc 0 (P.D γ.val).rim)
        (P.disks disk) (C*b/N) dates (fun _ => Y side) := by
    have hDomain : dates ×ˢ Y side ⊆ (B.D γ.val).domain := by
      rintro ⟨t,q⟩ ⟨ht,hq⟩
      have ht' := hDates t ht
      have htJ : t ∈ Icc 0 (J.T/2) := ⟨ht'.1.le,ht'.2.le.trans ht₀⟩
      obtain ⟨_,hLower,hUpper,_⟩ := hRay t (Ioo_subset_Icc_self ht')
      have hDist := (dist_norm_norm_le q (y t)).trans (hSupport t ht q hq)
      rw [Real.dist_eq,abs_le] at hDist
      obtain ⟨hFaceL,hFaceR⟩ := abs_le.mp (hFace t ht)
      have h₁ : D.depth/(2*(N:ℝ)) = 4*(D.depth/(8*(N:ℝ))) := by field_simp; ring
      have h₂ : 3*D.depth/(N:ℝ) = 24*(D.depth/(8*(N:ℝ))) := by field_simp; ring
      have h₃ : 2*D.depth/(N:ℝ) = 16*(D.depth/(8*(N:ℝ))) := by field_simp; ring
      have hPos : 0 < D.depth/(8*(N:ℝ)) := by have := D.depthPositive; positivity
      rw [h₁] at hLower
      rw [h₂] at hδN
      rw [h₃] at hUpper
      refine J.domain_of_radial (u := 3*J.T/4) γ.property (by linarith [J.posTime])
        ⟨ht'.1,htJ.2.trans_lt (by linarith [J.posTime])⟩ ?_
      have hBottom := hGap γ.val γ.property t htJ
      exact ⟨by linarith only [hBottom,hUpper,hFaceR,hDist.1,hδN,hPos],
        by linarith only [hLower,hFaceL,hDist.2,hPos]⟩
    exact (pilotGrazingEndpoint_fits (B.F γ.val) (P.disks disk) hCompact (hY side)
      (hDatesIn γ) hDomain hNp D.depthPositive hlo hAng (div_le_div_of_nonneg_right hWidth hn.le)
      (fun t ht => hRay t (Ioo_subset_Icc_self (hDates t ht))) hFace hSupport).2
  have hActual := fit β (fun t ht =>
    hErr ⟨β.property,⟨(hDates t ht).1.le,(hDates t ht).2.le.trans ht₀⟩⟩
      ⟨θ.property,⟨(hDates t ht).1.le,(hDates t ht).2.le.trans ht₀⟩⟩ hPred)
  refine ⟨fit θ (fun t _ => ?_),hActual,pilotGrazing_fit_collar β disk hActual⟩
  rw [sub_self,abs_zero]
  exact div_nonneg D.depthPositive.le (by positivity)

end QG.Scalar.Measurements.Stations
