import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingMargin

/-! The grazing comparison at a time selected from explicit common bounds. -/

noncomputable section
open Set Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel Canonical QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open private short_gap tangent_bound normalized_tangent from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingMargin

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The original grazing comparison with the time and angular and radial budgets supplied. -/
theorem pilotGrazing_ray_margin_at {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {b : ℝ} {z : Label} {G : Canonical.Null.Diamond e b z}
    (J : PilotGrazingChart G) (D : PilotSettings.Design) (O : ScalarModel.Null.Disk)
    {m τ : ℝ} (hm : 0 < m) (hτT : τ ≤ J.T)
    (hτO : (J.M / J.lo) * τ ≤ O.radius / 2)
    (hτG : ∀ t ∈ Icc 0 τ, gronwallBound 0 J.A
      (J.A * D.depth + J.M * ((b / (J.lo * m)) ^ 2 * D.grazingSine ^ 2)) t ≤ D.depth / 2) :
    let S := (b / (J.lo * m)) ^ 2 * D.grazingSine ^ 2
    ∀ {N : ℕ} {K : ℝ}, max 1 (2 * S) ≤ (N : ℝ) → 0 < K →
      ∀ {y p : ℝ → Space3}, ScalarModel.Stations.ray G.g 0 J.T y p →
      (∀ t ∈ Icc 0 J.T, ‖y t‖ ∈ Ioo J.lo J.hi ∧ m * K ≤ ‖p t‖) →
      (b - ‖y 0‖ = D.depth / N) → ‖p 0‖ = K → ⟪y 0, p 0⟫_ℝ < 0 →
      (1 - (⟪y 0, p 0⟫_ℝ / (‖y 0‖ * K)) ^ 2 = D.grazingSine ^ 2 / N) →
      StationPlacement.direction (y 0) = O.center →
      ∀ t ∈ Icc 0 τ,
        D.depth / (2 * N) ≤ J.R t - ‖y t‖ ∧ J.R t - ‖y t‖ ≤ 2 * D.depth / N ∧
        ⟪y t, p t⟫_ℝ < 0 ∧
        dist (StationPlacement.direction (y t)) O.center ≤ (J.M / J.lo) * Real.sqrt (S / N) * t ∧
        Metric.ball (StationPlacement.direction (y t)) (O.radius / 2) ⊆ O.region := by
  intro S N K hN hK y p hray hAnn hDepth hK₀ hIn hSine hCenter
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hD := D.depthPositive
  have hN' : 0 < (N : ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans hN)
  have hSmall : S / N < 1 := by
    have h := (le_max_right 1 (2 * S)).trans hN
    rw [div_lt_iff₀ hN', one_mul]
    linarith
  have hzero : (0 : ℝ) ∈ Icc 0 J.T := ⟨le_rfl,J.time_pos.le⟩
  have hy (t : ℝ) (ht : t ∈ Icc 0 J.T) : y t ≠ 0 :=
    norm_pos_iff.mp (J.radius_pos.trans (hAnn t ht).1.1)
  have hCons := pilotGrazing_ray_momentumSq hray J.radius_pos.le J.radial_symbol
    (fun t ht => (hAnn t ht).1) (fun t ht => J.radial_smooth t ht _ (hAnn t ht).1)
  have hBound (t : ℝ) (ht : t ∈ Icc 0 J.T) :
      (‖grazingAngularPart (y t) (p t)‖ / ‖p t‖) ^ 2 ≤ S / N := by
    have hb₀ : ‖y 0‖ ≤ b := by linarith [div_nonneg hD.le hN'.le]
    have h := tangent_bound J.radius_pos hm hK
      (show 0 ≤ D.grazingSine ^ 2 / N by positivity) (hy 0 hzero) hb₀ hK₀
      (hAnn t ht).1.1.le (hAnn t ht).2 hSine (hCons t ht)
    simpa only [S, mul_div_assoc] using h
  have hNonzero (t : ℝ) (ht : t ∈ Icc 0 J.T) : ⟪y t,p t⟫_ℝ ≠ 0 := by
    intro h
    have hk := hBound t ht
    rw [normalized_tangent (hy t ht) (hray t ht).1, grazingUnitRadius, real_inner_smul_left,
      h, mul_zero, zero_div, (show (0 : ℝ) ^ 2 = 0 by norm_num), sub_zero] at hk
    exact (not_lt_of_ge hk) hSmall
  have hInward (t : ℝ) (ht : t ∈ Icc 0 J.T) : ⟪y t,p t⟫_ℝ < 0 := by
    by_contra! hOut
    have hCont : ContinuousOn (fun u => ⟪y u,p u⟫_ℝ) (Icc 0 t) := by
      apply ContinuousOn.inner
      · exact fun u hu => (hray u ⟨hu.1,hu.2.trans ht.2⟩).2.1.continuousAt.continuousWithinAt
      · exact fun u hu => (hray u ⟨hu.1,hu.2.trans ht.2⟩).2.2.continuousAt.continuousWithinAt
    obtain ⟨u, hu, hu₀⟩ := intermediate_value_Icc ht.1 hCont
      (show (0 : ℝ) ∈ Icc ⟪y 0,p 0⟫_ℝ ⟪y t,p t⟫_ℝ from ⟨hIn.le,hOut⟩)
    exact hNonzero u ⟨hu.1,hu.2.trans ht.2⟩ hu₀
  let ν (t : ℝ) := ⟪grazingUnitRadius (y t), p t⟫_ℝ / ‖p t‖
  have hAngle (t : ℝ) (ht : t ∈ Icc 0 J.T) : 0 ≤ 1 + ν t ∧ 1 + ν t ≤ S / N := by
    have hp' : 0 < ‖p t‖ := norm_pos_iff.mpr (hray t ht).1
    have hν : ν t ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg ?_ hp'.le
      rw [grazingUnitRadius, real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hInward t ht).le
    have hν' : -1 ≤ ν t := by
      dsimp only [ν]
      rw [le_div_iff₀ hp']
      have hC := neg_le_of_abs_le (abs_real_inner_le_norm (grazingUnitRadius (y t)) (p t))
      rw [grazingUnitRadius_norm (hy t ht), one_mul] at hC
      simpa only [neg_one_mul] using hC
    have hB := hBound t ht
    rw [normalized_tangent (hy t ht) (hray t ht).1] at hB
    change 1 - ν t ^ 2 ≤ S / N at hB
    have hPlus : 0 ≤ 1 + ν t := by linarith
    have hProd := mul_nonneg (neg_nonneg.mpr hν) hPlus
    exact ⟨hPlus, by nlinarith only [hProd, hB]⟩
  let f (t : ℝ) := J.R t - ‖y t‖
  let f' (t : ℝ) := (J.v t ‖y t‖ + J.V t ‖y t‖) -
    (J.v t (J.R t) + J.V t (J.R t)) - J.v t ‖y t‖ * (1 + ν t)
  let u (t : ℝ) := (J.v t ‖y t‖ / (‖y t‖ * ‖p t‖)) • grazingAngularPart (y t) (p t)
  have hDeriv (t : ℝ) (ht : t ∈ Icc 0 J.T) :
      HasDerivAt f (f' t) t ∧ HasDerivAt (fun t => StationPlacement.direction (y t)) (u t) t := by
    obtain ⟨hv,hV⟩ := J.radial_smooth t ht _ (hAnn t ht).1
    obtain ⟨hd, _⟩ := pilotGrazing_ray_equations hray J.radial_symbol ht (hy t ht) (hAnn t ht).1 hv hV
    obtain ⟨hRad, hAng⟩ := pilotGrazing_radial_angular_deriv (hy t ht) (hray t ht).1 hd
    exact ⟨((J.face_ode t ht).sub hRad).congr_deriv (by dsimp only [f', ν]; ring), hAng⟩
  have hGapRate (t : ℝ) (ht : t ∈ Icc 0 J.T) :
      |f' t| ≤ J.A * |f t| + (J.M * S) / N := by
    obtain ⟨ha,ha'⟩ := hAngle t ht
    have hLip := J.inward_lip t ht _ (hAnn t ht).1
    have hSpeed := J.speed t ht _ (hAnn t ht).1
    dsimp only [f', f]
    calc
      _ ≤ |(J.v t ‖y t‖ + J.V t ‖y t‖) - (J.v t (J.R t) + J.V t (J.R t))| +
        |J.v t ‖y t‖ * (1 + ν t)| := abs_sub _ _
      _ ≤ J.A * |J.R t - ‖y t‖| + J.M * (S / N) := by
        rw [abs_mul, abs_of_nonneg ha]
        exact add_le_add hLip (mul_le_mul hSpeed ha' ha J.speed_nonneg)
      _ = _ := by ring
  have hAngularRate (t : ℝ) (ht : t ∈ Icc 0 J.T) :
      ‖u t‖ ≤ (J.M / J.lo) * Real.sqrt (S / N) := by
    have hr : 0 < ‖y t‖ := norm_pos_iff.mpr (hy t ht)
    have hp : 0 < ‖p t‖ := norm_pos_iff.mpr (hray t ht).1
    have hV := J.speed t ht _ (hAnn t ht).1
    have hΘ : ‖grazingAngularPart (y t) (p t)‖ / ‖p t‖ ≤ Real.sqrt (S / N) := by
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (div_nonneg hS hN'.le)]
      exact hBound t ht
    have hSpeed : |J.v t ‖y t‖| / ‖y t‖ ≤ J.M / J.lo :=
      (div_le_div_of_nonneg_right hV hr.le).trans
        (div_le_div_of_nonneg_left J.speed_nonneg J.radius_pos (hAnn t ht).1.1.le)
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hr hp)]
    calc
      _ = |J.v t ‖y t‖| / ‖y t‖ * (‖grazingAngularPart (y t) (p t)‖ / ‖p t‖) := by
        field_simp
      _ ≤ _ := mul_le_mul hSpeed hΘ (by positivity) (div_nonneg J.speed_nonneg J.radius_pos.le)
  have hST : Icc (0 : ℝ) τ ⊆ Icc 0 J.T := Icc_subset_Icc_right hτT
  have hGap := short_gap hN' hD J.lip_nonneg
    (show f 0 = D.depth / N by dsimp only [f]; rwa [J.initial_face])
    (fun t ht => (hDeriv t (hST ht)).1) (fun t ht => hGapRate t (hST ht)) hτG
  have hAng := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hDeriv t (hST ht)).2.hasDerivWithinAt)
    (fun t ht => hAngularRate t (hST (Ico_subset_Icc_self ht)))
  intro t ht
  have hDist : dist (StationPlacement.direction (y t)) O.center ≤
      (J.M / J.lo) * Real.sqrt (S / N) * t := by
    simpa only [dist_eq_norm, ← hCenter, sub_zero] using hAng t ht
  have hΘ : Real.sqrt (S / N) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hSmall.le
  refine ⟨(hGap t ht).1, (hGap t ht).2, hInward t (hST ht), hDist, ?_⟩
  intro q hq
  rw [ScalarModel.Null.Disk.region, Metric.mem_ball]
  have hClose : dist (StationPlacement.direction (y t)) O.center ≤ O.radius / 2 :=
    hDist.trans ((mul_le_mul_of_nonneg_right (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hΘ
        (div_nonneg J.speed_nonneg J.radius_pos.le)) ht.1).trans
      ((mul_le_mul_of_nonneg_left ht.2 (div_nonneg J.speed_nonneg J.radius_pos.le)).trans hτO))
  have hq' := Metric.mem_ball.mp hq
  linarith [dist_triangle q (StationPlacement.direction (y t)) O.center]

end QG.Scalar.Measurements.Stations
