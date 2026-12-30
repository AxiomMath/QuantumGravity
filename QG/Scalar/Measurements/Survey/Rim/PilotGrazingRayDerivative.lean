import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayChart
import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayCone
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingMargin

/-! Uniform radial approximation to the cone derivative on the actual grazing ray. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Canonical
open QG.Scalar.Laboratory QG.Scalar.Laboratory.PilotGrazingSelectedRimJet
open QG.Scalar.Laboratory.PilotGrazingChronologicalRank
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)
open scoped Classical InnerProductSpace Topology ContDiff
variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {H : Harmonics}

open QG.Scalar.Laboratory.NativePilotAdmission
open private tangent_bound normalized_tangent from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingMargin
open private uprightCone from QG.Scalar.Measurements.Survey.Apparatus.PilotBondiChart

private theorem grazingFixedDerivative {g : Param × Param → ℝ} {θ : Param} {q : Param}
    (hg : DifferentiableAt ℝ g (θ,q)) (a : Param) :
    fderiv ℝ (fun β => g (β,q)) θ a = fderiv ℝ g (θ,q) (a,0) := by
  have hMap := (hasFDerivAt_id (𝕜 := ℝ) θ).prodMk (hasFDerivAt_const q θ)
  have hEq := (hg.hasFDerivAt.comp θ hMap).fderiv
  exact congrFun (congrArg DFunLike.coe hEq) a

private theorem grazingInwardError {y p : Space3} (hy : y ≠ 0) (hp : 0 < ‖p‖)
    (hIn : ⟪y,p⟫_ℝ < 0) {s : ℝ} (h : (‖grazingAngularPart y p‖ / ‖p‖)^2 ≤ s) :
    0 ≤ ‖p‖ + ⟪grazingUnitRadius y,p⟫_ℝ ∧
      ‖p‖ + ⟪grazingUnitRadius y,p⟫_ℝ ≤ ‖p‖ * s := by
  let ν : ℝ := ⟪grazingUnitRadius y,p⟫_ℝ / ‖p‖
  have hν : ν ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ hp.le
    rw [grazingUnitRadius, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hIn.le
  have hν' : -1 ≤ ν := by
    dsimp only [ν]
    rw [le_div_iff₀ hp]
    have hC := neg_le_of_abs_le (abs_real_inner_le_norm (grazingUnitRadius y) p)
    rw [grazingUnitRadius_norm hy, one_mul] at hC
    simpa only [neg_one_mul] using hC
  have hSmall : 1 - ν^2 ≤ s := (normalized_tangent hy (norm_pos_iff.mp hp)) ▸ h
  have hPlus : 0 ≤ 1 + ν := by linarith
  have hProd := mul_nonneg (neg_nonneg.mpr hν) hPlus
  have hPlusSmall : 1 + ν ≤ s := by nlinarith only [hProd, hSmall]
  have hEq : ‖p‖ * (1 + ν) = ‖p‖ + ⟪grazingUnitRadius y,p⟫_ℝ := by
    dsimp only [ν]
    field_simp [hp.ne']
  rw [← hEq]
  exact ⟨mul_nonneg hp.le hPlus, mul_le_mul_of_nonneg_left hPlusSmall hp.le⟩

theorem SeedBox.pilot_grazingRayDerivative (B : SeedBox e hχ b τ center) (hτ : 0 < τ)
    {C : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C)
    {I : Band} (hI : I.B ≤ 7*b/8)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (J : SeedPilotAnnulus B) (D : PilotSettings.Design) {ε : ℝ} (hε : 0 < ε) :
    let v := fun (θ : Param) t s => (B.A θ).lightSpeed (t,s)
    let u := fun (θ : Param) t s => (B.A θ).shift (t,s)
    let d := incomingSensitivity v u (fun θ => (B.F θ).radius)
    ∀ᶠ N : ℕ in atTop, ∀ θ ∈ closedBall center B.r, ∀ t₀ ∈ Ioc 0 J.T,
      ∀ (y p : ℝ → Space3), ScalarModel.Stations.ray (B.D θ).g 0 t₀ y p →
      b - ‖y 0‖ = D.depth / N → ‖p 0‖ = 1 →
      1 - (⟪y 0,p 0⟫_ℝ / ‖y 0‖)^2 = D.grazingSine^2 / N →
      (∀ t ∈ Icc 0 t₀, ‖y t‖ ∈ Ioo J.lo J.hi ∧ 1/2 ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2 ∧
        D.depth / (2*N) ≤ (B.F θ).radius t - ‖y t‖ ∧
        (B.F θ).radius t - ‖y t‖ ≤ 2*D.depth / N ∧ ⟪y t,p t⟫_ℝ < 0) →
      ∀ t ∈ Icc 0 t₀, ∀ a : Param,
        |fderiv ℝ (fun β => ScalarModel.Stations.coneFrequency (B.D β).g t (y t) (p t)) θ a -
          ‖p t‖ * rowApply (d θ t) a| ≤ ε * ‖a‖ := by
  intro v u d
  let X := closedBall center B.r
  let Q := X ×ˢ (Icc 0 J.T ×ˢ Icc J.lo J.hi)
  let U := (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ (Ioo (-τ) τ ×ˢ Ioi (0 : ℝ))
  let g (q : Param × Param) := v q.1 q.2.1 q.2.2 + u q.1 q.2.1 q.2.2
  let shift (q : Param × Param) := u q.1 q.2.1 q.2.2
  have hOpen : IsOpen U :=
    (B.opened.inter (isOpen_lt continuous_const continuous_fst)).prod (isOpen_Ioo.prod isOpen_Ioi)
  have hQ : IsCompact Q := (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)
  have hConv : Convex ℝ Q := (convex_closedBall _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have hDates (t : ℝ) (ht : t ∈ Icc 0 J.T) : t ∈ Ioo (-τ) τ :=
    ⟨(neg_lt_zero.mpr hτ).trans_le ht.1,
      ht.2.trans_lt ((J.cap.trans_le (min_le_right _ _)).trans (half_lt_self hτ))⟩
  have hQU : Q ⊆ U := fun q hq =>
    ⟨⟨B.covers hq.1, B.pilot_positive hq.1⟩, hDates q.2.1 hq.2.1, J.posRadius.trans_le hq.2.2.1⟩
  obtain ⟨hv, hu⟩ := B.pilot_radial_contDiffOn hτ V hI E hLift hRadius
  have hg : ContDiffOn ℝ ∞ g U := hv.add hu
  have hs : ContDiffOn ℝ ∞ shift U := hu
  have hdg : ContDiffOn ℝ 1 (fderiv ℝ g) U := hg.fderiv_of_isOpen hOpen (by simp)
  have hds : ContinuousOn (fderiv ℝ shift) U := hs.continuousOn_fderiv_of_isOpen hOpen (by simp)
  obtain ⟨Lip, hLip⟩ := pilotCompact_lipschitzOnWith hQ hConv hOpen hQU hdg
  obtain ⟨M₀, hM₀⟩ := hQ.exists_bound_of_continuousOn (hds.mono hQU)
  let M := max 0 M₀
  have hM : 0 ≤ M := le_max_left _ _
  let S := (b / (J.lo * (1/2)))^2 * D.grazingSine^2
  have hS : 0 ≤ S := by positivity
  let error := 2 * (Lip:ℝ) * (2*D.depth) + 2*S*M
  let n₀ : ℕ := ⌈error / ε⌉₊
  filter_upwards [eventually_gt_atTop (0:ℕ), eventually_gt_atTop n₀] with N hN hLarge
  have hNp : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hSmall : error / (N:ℝ) ≤ ε := by
    have hNerr := (Nat.le_ceil (error / ε)).trans (Nat.cast_le.mpr hLarge.le)
    apply (div_le_iff₀ hNp).mpr
    simpa only [mul_comm] using (div_le_iff₀ hε).mp hNerr
  intro θ hθ t₀ ht₀ y p hRay hDepth hLaunch hSine hAnn t ht a
  let chart := J.charts θ hθ
  obtain ⟨hTime, hLo, hHi, _, _, _, _, _⟩ := J.charts_eq θ hθ
  have hTimeSub : Icc 0 t₀ ⊆ Icc 0 chart.T :=
    Icc_subset_Icc_right (ht₀.2.trans (le_of_eq hTime.symm))
  have hRadiusSub (r : ℝ) (hr : r ∈ Ioo J.lo J.hi) : r ∈ Ioo chart.lo chart.hi := by
    change r ∈ Ioo (J.charts θ hθ).lo (J.charts θ hθ).hi
    simpa only [hLo, hHi] using hr
  have hCons := pilotGrazing_ray_momentumSq hRay J.posRadius.le
    (fun s hs' z hz => chart.radial_symbol s (hTimeSub hs') z (hRadiusSub _ hz))
    (fun s hs' => (hAnn s hs').1)
    (fun s hs' => chart.radial_smooth s (hTimeSub hs') _ (hRadiusSub _ (hAnn s hs').1))
  have hZero : (0:ℝ) ∈ Icc 0 t₀ := ⟨le_rfl,ht₀.1.le⟩
  have hY₀ : y 0 ≠ 0 := norm_pos_iff.mp (J.posRadius.trans (hAnn 0 hZero).1.1)
  have hY : 0 < ‖y t‖ := J.posRadius.trans (hAnn t ht).1.1
  have hP : 0 < ‖p t‖ := (by norm_num : (0:ℝ) < 1/2).trans_le (hAnn t ht).2.1
  have hB₀ : ‖y 0‖ ≤ b := by linarith [div_nonneg D.depthPositive.le hNp.le]
  have hTan : (‖grazingAngularPart (y t) (p t)‖ / ‖p t‖)^2 ≤ S / N := by
    have h := tangent_bound J.posRadius (by norm_num : (0:ℝ) < 1/2)
      (zero_lt_one : (0:ℝ) < 1) (by positivity : 0 ≤ D.grazingSine^2 / (N:ℝ))
      hY₀ hB₀ hLaunch (hAnn t ht).1.1.le (by simpa only [mul_one] using (hAnn t ht).2.1)
      (by simpa only [mul_one] using hSine) (hCons t ht)
    simpa only [S, mul_div_assoc] using h
  let α := ⟪grazingUnitRadius (y t),p t⟫_ℝ
  have hAngle := grazingInwardError (norm_pos_iff.mp hY) hP (hAnn t ht).2.2.2.2.2 hTan
  have hAngleBound : ‖p t‖ + α ≤ 2 * (S/N) :=
    hAngle.2.trans (mul_le_mul_of_nonneg_right (hAnn t ht).2.2.1 (div_nonneg hS hNp.le))
  let r := ‖y t‖
  let R := (B.F θ).radius t
  let q : Param × Param := (θ,t,r)
  let qR : Param × Param := (θ,t,R)
  have htT : t ∈ Icc 0 J.T := ⟨ht.1,ht.2.trans ht₀.2⟩
  have hq : q ∈ Q := ⟨hθ, htT, Ioo_subset_Icc_self (hAnn t ht).1⟩
  have hqR : qR ∈ Q := ⟨hθ, htT, Ioo_subset_Icc_self
    (J.faceRadius θ hθ t ⟨(neg_nonpos.mpr J.posTime.le).trans htT.1,htT.2⟩)⟩
  have hGap : 0 ≤ R-r :=
    (div_nonneg D.depthPositive.le (mul_nonneg (by norm_num) hNp.le)).trans (hAnn t ht).2.2.2.1
  have hDist : dist q qR = R-r := by
    simp only [q,qR,Prod.dist_eq,dist_self,Real.dist_eq]
    rw [abs_sub_comm r R, abs_of_nonneg hGap, max_eq_right hGap, max_eq_right hGap]
  have hDiff : ‖fderiv ℝ g q - fderiv ℝ g qR‖ ≤ (Lip:ℝ) * (2*D.depth/N) := by
    have h := hLip.dist_le_mul q hq qR hqR
    rw [dist_eq_norm (fderiv ℝ g q) (fderiv ℝ g qR), hDist] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hAnn t ht).2.2.2.2.1 Lip.coe_nonneg)
  have hShift : ‖fderiv ℝ shift q‖ ≤ M := (hM₀ q hq).trans (le_max_right _ _)
  have hgAt : DifferentiableAt ℝ g q :=
    (hg.contDiffAt (hOpen.mem_nhds (hQU hq))).differentiableAt (by simp)
  have hgRAt : DifferentiableAt ℝ g qR :=
    (hg.contDiffAt (hOpen.mem_nhds (hQU hqR))).differentiableAt (by simp)
  have hsAt : DifferentiableAt ℝ shift q :=
    (hs.contDiffAt (hOpen.mem_nhds (hQU hq))).differentiableAt (by simp)
  have hCone : (fun β => ScalarModel.Stations.coneFrequency (B.D β).g t (y t) (p t)) =
      fun β => ‖p t‖ * g (β,t,r) - (‖p t‖ + α) * shift (β,t,r) := by
    funext β
    have htReg : (t,‖y t‖) ∈ (B.A β).region := by
      rw [B.pilot_region]
      exact ⟨hDates t htT,mem_univ _⟩
    rw [uprightCone (B.A β) htReg hY]
    dsimp only [pilotRadialCone,g,shift,v,u,r,α]
    ring
  have hMap := (hasFDerivAt_id (𝕜 := ℝ) θ).prodMk (hasFDerivAt_const (t,r) θ)
  have hgFixed := hgAt.hasFDerivAt.comp θ hMap
  have hsFixed := hsAt.hasFDerivAt.comp θ hMap
  have hConeD : fderiv ℝ (fun β => ScalarModel.Stations.coneFrequency (B.D β).g t (y t) (p t)) θ a =
      ‖p t‖ * fderiv ℝ g q (a,0) - (‖p t‖ + α) * fderiv ℝ shift q (a,0) := by
    rw [hCone]
    have hDeriv := ((hgFixed.const_mul ‖p t‖).sub (hsFixed.const_mul (‖p t‖ + α))).fderiv
    exact congrFun (congrArg DFunLike.coe hDeriv) a
  have hRef : rowApply (d θ t) a = fderiv ℝ g qR (a,0) := by
    rw [incomingSensitivity_apply]
    exact grazingFixedDerivative hgRAt a
  have haNorm : ‖((a,0) : Param × Param)‖ = ‖a‖ := by simp [Prod.norm_def]
  have hDiffA := ((fderiv ℝ g q - fderiv ℝ g qR).le_opNorm ((a,0) : Param × Param)).trans
    (mul_le_mul_of_nonneg_right hDiff (norm_nonneg _))
  have hShiftA := ((fderiv ℝ shift q).le_opNorm ((a,0) : Param × Param)).trans
    (mul_le_mul_of_nonneg_right hShift (norm_nonneg _))
  rw [haNorm] at hDiffA hShiftA
  rw [hConeD, hRef, show
    ‖p t‖ * fderiv ℝ g q (a,0) - (‖p t‖ + α) * fderiv ℝ shift q (a,0) -
        ‖p t‖ * fderiv ℝ g qR (a,0) =
      ‖p t‖ * (fderiv ℝ g q - fderiv ℝ g qR) (a,0) -
        (‖p t‖ + α) * fderiv ℝ shift q (a,0) by
    simp only [sub_apply]
    ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hP.le, abs_of_nonneg hAngle.1,
    ← Real.norm_eq_abs, ← Real.norm_eq_abs]
  calc
    _ ≤ 2 * ((Lip:ℝ)*(2*D.depth/N)*‖a‖) + (2*(S/N)) * (M*‖a‖) :=
      add_le_add (mul_le_mul (hAnn t ht).2.2.1 hDiffA (norm_nonneg _) (by norm_num))
        (mul_le_mul hAngleBound hShiftA (norm_nonneg _) (by positivity))
    _ = (error/N)*‖a‖ := by dsimp only [error]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hSmall (norm_nonneg _)

end QG.Scalar.Measurements.Stations
