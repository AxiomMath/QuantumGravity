import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPlacementSupport

/-! Motion of the ray relative to a fixed endpoint reciprocal list. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical
open Canonical.PilotSettings Canonical.StationSources QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Barriers (modes)
open scoped ContDiff InnerProductSpace

set_option autoImplicit false

set_option maxHeartbeats 4000000

open private bumpDates_radius from QG.Scalar.Measurements.Survey.Rim.PilotChosenSchedule

/-- The chosen bump width pays the position increment, and a uniform
covector velocity bound pays the momentum increment. -/
theorem SeedPilotAnnulus.installedMotion {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    {B : SeedBox e hχ b τ center} (J : SeedPilotAnnulus B)
    {F : Geometry.Dirichlet.StationaryEnergy c} (hLift : e.lift = F.lift) (hRadius : e.radius ≤ F.radius)
    (hτ : 0 < τ) {C₀ : ℝ}
    (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse modes (B.D θ) true C₀)
    {I : Band} (hI : I.B ≤ 7*b/8) :
    ∃ radius ≥ (1:ℝ), ∀ {N : ℕ}, 0 < N → ∀ {t₀ : ℝ}, t₀ ≤ J.T →
    ∀ θ ∈ closedBall center B.r, ∀ (y p : ℝ → Space3),
    ScalarModel.Stations.ray (B.D θ).g 0 t₀ y p →
    (∀ t ∈ Icc 0 t₀, ‖y t‖ ∈ Ioo J.lo J.hi ∧ 1/2 ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2) →
    ∀ (D : PilotSettings.Design) (i : Fin 6), D.width i ≤ 1/(1024*(|J.M|+1)) →
    ∀ d ∈ Icc 0 t₀, ∀ t ∈ bumpDates (D.endBump N i) d, t ∈ Icc 0 t₀ →
      let w := (1/32:ℝ)/(N:ℝ)
      dist (y t) (y d) ≤ w/16 ∧ dist (p t) (p d) ≤ radius*w/2 := by
  let U := (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ (Ioo (-τ) τ ×ˢ Ioi (0 : ℝ))
  let Q := closedBall center B.r ×ˢ (Icc 0 J.T ×ˢ Icc J.lo J.hi)
  have hOpen : IsOpen U :=
    (B.opened.inter (isOpen_lt continuous_const continuous_fst)).prod (isOpen_Ioo.prod isOpen_Ioi)
  have hStrip : J.T < τ :=
    (J.cap.trans_le (min_le_right _ _)).trans (half_lt_self hτ)
  have hQU : Q ⊆ U := by
    rintro ⟨θ, t, r⟩ ⟨hθ, ht, hr⟩
    exact ⟨⟨B.covers hθ, B.pilot_positive hθ⟩,
      ⟨(neg_lt_zero.mpr hτ).trans_le ht.1, ht.2.trans_lt hStrip⟩,
      J.posRadius.trans_le hr.1⟩
  let speed (a : Param × Param) := (B.A a.1).lightSpeed a.2
  let shift (a : Param × Param) := (B.A a.1).shift a.2
  have smooth : ContDiffOn ℝ ∞ speed U ∧ ContDiffOn ℝ ∞ shift U :=
    B.pilot_radial_contDiffOn hτ V hI F hLift hRadius
  let radial : Param × Param := (0, 0, 1)
  let speedD (a : Param × Param) := fderiv ℝ speed a radial
  let shiftD (a : Param × Param) := fderiv ℝ shift a radial
  have hSpeedD : ContinuousOn speedD Q :=
    ((smooth.1.continuousOn_fderiv_of_isOpen hOpen (by simp)).clm_apply
      continuousOn_const).mono hQU
  have hShiftD : ContinuousOn shiftD Q :=
    ((smooth.2.continuousOn_fderiv_of_isOpen hOpen (by simp)).clm_apply
      continuousOn_const).mono hQU
  have sectionDeriv (g : Param × Param → ℝ) (hg : ContDiffOn ℝ ∞ g U)
      (θ : Param) (t r : ℝ) (ha : (θ, t, r) ∈ Q) :
      deriv (fun s : ℝ => g (θ, t, s)) r = fderiv ℝ g (θ, t, r) radial := by
    have hLine : HasDerivAt (fun s : ℝ => (θ, t, s)) radial r :=
      (hasDerivAt_const r θ).prodMk ((hasDerivAt_const r t).prodMk (hasDerivAt_id r))
    have hG := (hg.contDiffAt (hOpen.mem_nhds (hQU ha))).differentiableAt (by simp)
    exact (hG.hasFDerivAt.comp_hasDerivAt r hLine).deriv
  -- Bound the momentum equation on the compact annulus and independent
  -- closed balls for the radial unit vector and the covector.
  let X := (Param × Param) × (Space3 × Space3)
  let Ω : Set X := Q ×ˢ (closedBall (0 : Space3) 1 ×ˢ closedBall (0 : Space3) 2)
  let velocity (a : X) : Space3 :=
    let v := a.2.2
    let n := a.2.1
    let l := ⟪n, v⟫_ℝ
    let s := shift a.1 / a.1.2.2
    (-(speedD a.1 * ‖v‖) + shiftD a.1 * l - s * l) • n + s • v
  have hVelocity : ContinuousOn velocity Ω := by
    have hn : ContinuousOn (fun a : X => a.2.1) Ω := continuous_snd.fst.continuousOn
    have hp : ContinuousOn (fun a : X => a.2.2) Ω := continuous_snd.snd.continuousOn
    have hRadius : ContinuousOn (fun a : X => a.1.2.2) Ω := continuous_fst.snd.snd.continuousOn
    have hProject : MapsTo Prod.fst Ω Q := fun _ ha => ha.1
    have hShift := (smooth.2.continuousOn.mono hQU).comp continuous_fst.continuousOn hProject
    have hS := hShift.div hRadius (fun _ ha => (J.posRadius.trans_le ha.1.2.2.1).ne')
    have hDv := hSpeedD.comp continuous_fst.continuousOn hProject
    have hDs := hShiftD.comp continuous_fst.continuousOn hProject
    have hL : ContinuousOn (fun a : X => ⟪a.2.1, a.2.2⟫_ℝ) Ω := hn.inner hp
    exact ((((hDv.mul hp.norm).neg.add (hDs.mul hL)).sub (hS.mul hL)).smul hn).add (hS.smul hp)
  have hCompact : IsCompact Ω :=
    ((isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨A, hA⟩ := hCompact.exists_bound_of_continuousOn hVelocity
  let radius := max 1 A
  have hRadiusOne : 1 ≤ radius := le_max_left _ _
  refine ⟨radius, hRadiusOne, ?_⟩
  intro N hN t₀ ht₀ θ hθ y p hRay hAnn
  let chart := J.charts θ hθ
  obtain ⟨hT, hlo, hhi, _, hM, _, hv, hShift⟩ := J.charts_eq θ hθ
  have hChartDates : Icc (0 : ℝ) t₀ ⊆ Icc 0 chart.T :=
    Icc_subset_Icc_right (hT.symm ▸ ht₀)
  have hAnnChart (s : ℝ) (hs : s ∈ Icc 0 t₀) : ‖y s‖ ∈ Ioo chart.lo chart.hi := by
    rw [hlo, hhi]
    exact (hAnn s hs).1
  have hNormal (s : ℝ) (hs : s ∈ Icc 0 t₀) : y s ≠ 0 :=
    norm_pos_iff.mp (J.posRadius.trans (hAnn s hs).1.1)
  have hShiftBound (s : ℝ) (hs : s ∈ Icc 0 t₀) : |chart.V s ‖y s‖| ≤ chart.M := by
    have hDate : s ∈ Icc (-J.T) J.T :=
      ⟨(neg_nonpos.mpr J.posTime.le).trans hs.1, hs.2.trans ht₀⟩
    have hSpeed := chart.speed s (hChartDates hs) _ (hAnnChart s hs)
    rw [hv] at hSpeed
    rw [hShift]
    exact (J.shift θ hθ s hDate _ (Ioo_subset_Icc_self (hAnn s hs).1)).le.trans
      ((le_abs_self _).trans hSpeed)
  let state (s : ℝ) : X := ((θ, s, ‖y s‖), grazingUnitRadius (y s), p s)
  have hState (s : ℝ) (hs : s ∈ Icc 0 t₀) : state s ∈ Ω := by
    refine ⟨⟨hθ, ⟨hs.1, hs.2.trans ht₀⟩, Ioo_subset_Icc_self (hAnn s hs).1⟩, ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right, grazingUnitRadius_norm (hNormal s hs)]
    · exact mem_closedBall.mpr (by rw [dist_zero_right]; exact (hAnn s hs).2.2)
  have hDeriv (s : ℝ) (hs : s ∈ Icc 0 t₀) : HasDerivAt p (velocity (state s)) s := by
    obtain ⟨hspeed, hshift⟩ := chart.radial_smooth s (hChartDates hs) _ (hAnnChart s hs)
    have hEq := (pilotGrazing_ray_equations hRay
      (fun a ha => chart.radial_symbol a (hChartDates ha)) hs (hNormal s hs)
      (hAnnChart s hs) hspeed hshift).2
    have hDv : deriv (chart.v s) ‖y s‖ = speedD (θ, s, ‖y s‖) := by
      rw [hv]
      exact sectionDeriv speed smooth.1 _ _ _ (hState s hs).1
    have hDs : deriv (chart.V s) ‖y s‖ = shiftD (θ, s, ‖y s‖) := by
      rw [hShift]
      exact sectionDeriv shift smooth.2 _ _ _ (hState s hs).1
    rw [hDv, hDs, hShift] at hEq
    exact hEq
  intro D i hWidth d hd t hBump ht w
  have hNReal : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hElapsed : |t-d| ≤ D.width i/N := bumpDates_radius D hN i d hBump
  have hWidthScaled : (|J.M|+1)*D.width i ≤ (1:ℝ)/1024 := by
    have h := (le_div_iff₀ (by positivity : 0 < 1024*(|J.M|+1))).mp hWidth
    nlinarith only [h]
  constructor
  · have hSpeed : chart.M + chart.M ≤ 2*(|J.M|+1) := by
      rw [hM]
      linarith [le_abs_self J.M]
    calc
      dist (y t) (y d) ≤ (chart.M + chart.M) * |t-d| :=
        pilotGrazing_position_lipschitz chart (hT.symm ▸ ht₀) hRay hAnnChart hShiftBound hd ht
      _ ≤ (2*(|J.M|+1)) * (D.width i/N) :=
        mul_le_mul hSpeed hElapsed (abs_nonneg _) (by positivity)
      _ = (2*((|J.M|+1)*D.width i))/(N:ℝ) := by ring
      _ ≤ (2*((1:ℝ)/1024))/(N:ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hWidthScaled zero_le_two) hNReal.le
      _ = w/16 := by dsimp only [w]; ring
  · have hSpan : |t-d| ≤ w/2 := calc
      _ ≤ D.width i/N := hElapsed
      _ ≤ ((1:ℝ)/1024)/N := div_le_div_of_nonneg_right
        ((le_mul_of_one_le_left (D.widthPositive i).le (by simp)).trans hWidthScaled) hNReal.le
      _ ≤ ((1:ℝ)/64)/N := div_le_div_of_nonneg_right (by norm_num) hNReal.le
      _ = w/2 := by dsimp only [w]; ring
    have hMove := (convex_Icc (0:ℝ) t₀).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hDeriv s hs).hasDerivWithinAt) (fun s hs => hA _ (hState s hs)) hd ht
    rw [Real.norm_eq_abs] at hMove
    calc
      dist (p t) (p d) ≤ A * |t-d| := by simpa only [dist_eq_norm] using hMove
      _ ≤ radius * (w/2) :=
        mul_le_mul (le_max_right _ _) hSpan (abs_nonneg _) (zero_le_one.trans hRadiusOne)
      _ = radius*w/2 := (mul_div_assoc radius w 2).symm

end QG.Scalar.Measurements.Stations
