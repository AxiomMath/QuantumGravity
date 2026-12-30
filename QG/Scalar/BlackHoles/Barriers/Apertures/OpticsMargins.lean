import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureOpticsPath
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureOpticsBound
import QG.Canonical.BlackHoles.Exterior
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The two shut transitions contribute a strictly subunit term on every
valid label after one common dyadic floor. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel.BH
open QG.Canonical.Aperture (Family Travel lightSource path massRange)
open scoped Topology

namespace QG.Scalar.Barriers

private theorem optics_label_scales {s : Schedule} {l : Tag} (hv : QG.Canonical.BH.valid s l)
    (hr : 16 ≤ r l.1) :
    1 ≤ K l ∧ K l ≤ M l ∧ M l ≤ total l ∧ total l ≤ 3*r l.1 ∧ total l/M l ≤ 16/15 := by
  have hc : total l ∈ Icc (0.45*r l.1) (2.1*r l.1) := hv.2.1
  have hc₀ : 0 ≤ total l := by linarith only [hc.1, hr]
  have hp : 0 ≤ prompt l := le_min hv.2.2.1 (by norm_num)
  have hp' : prompt l ≤ 1/16 := min_le_right _ _
  have hlow : total l*(15/16) ≤ M l :=
    mul_le_mul_of_nonneg_left (by linarith only [hp']) hc₀
  have hu : M l ≤ total l := by
    unfold M
    exact mul_le_of_le_one_right hc₀ (by linarith only [hp])
  have hm : r l.1/3 ≤ M l := by linarith only [hc.1, hlow, hr]
  have hm₀ : 0 < M l := by linarith only [hm, hr]
  have hr₀ : 0 ≤ r l.1 := by linarith only [hr]
  have hK : (1:ℝ) ≤ K l := Real.one_le_sqrt.mpr (by linarith only [hr])
  have hKm : K l ≤ M l := by
    have h := mul_nonneg (show (0:ℝ) ≤ r l.1 - 9 by linarith only [hr]) hr₀
    exact ((Real.sqrt_le_left (by positivity : 0 ≤ r l.1/3)).mpr (by nlinarith only [h])).trans hm
  refine ⟨hK, hKm, hu, by linarith only [hc.2, hr], (div_le_iff₀ hm₀).mpr ?_⟩
  linarith only [hlow]

private theorem optics_log_ratio_bound {s : Schedule} {l : Tag} (hv : QG.Canonical.BH.valid s l)
    (hr : 16 ≤ r l.1) {p : ℝ} (hp : p ∈ Icc (K l/8) ((M l)^(5/2:ℝ))) :
    |Real.log (p/((total l)^(5/2:ℝ)/M l))| ≤ 5*Real.log (r l.1) := by
  let R := r l.1
  let m := M l
  let e := total l
  let b₀ := e^(5/2:ℝ)/m
  obtain ⟨hK, hKm, hme, heR, _⟩ := optics_label_scales hv hr
  have hR₀ : 0 < R := by linarith only [hr]
  have hR₁ : 1 ≤ R := by linarith only [hr]
  have hm₁ : 1 ≤ m := hK.trans hKm
  have he₁ : 1 ≤ e := hm₁.trans hme
  have hm₀ : 0 < m := zero_lt_one.trans_le hm₁
  have he₀ : 0 < e := zero_lt_one.trans_le he₁
  have hp₁ : 1/8 ≤ p := by linarith only [hp.1,hK]
  have hp₀ : 0 < p := (by norm_num : (0:ℝ)<1/8).trans_le hp₁
  have hb₀ : 0 < b₀ := div_pos (Real.rpow_pos_of_pos he₀ _) hm₀
  have hratioUpper : p/b₀ ≤ m := by
    apply (div_le_iff₀ hb₀).mpr
    change p ≤ m*(e^(5/2:ℝ)/m)
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hm₀.ne']
    exact hp.2.trans (Real.rpow_le_rpow hm₀.le hme (by norm_num))
  have hRsq : 3*R ≤ R^2 := by
    nlinarith only [mul_nonneg (show (0:ℝ) ≤ R-3 by linarith only [hr]) hR₀.le]
  have hUpper : Real.log (p/b₀) ≤ 2*Real.log R := by
    have h := Real.log_le_log (div_pos hp₀ hb₀) (hratioUpper.trans (hme.trans (heR.trans hRsq)))
    rwa [Real.log_pow] at h
  have hbUpper : b₀ ≤ 27*R^3 := calc
    b₀ ≤ e^(5/2:ℝ) := div_le_self (Real.rpow_nonneg he₀.le _) hm₁
    _ ≤ e^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le he₁ (by norm_num)
    _ = e^3 := Real.rpow_natCast e 3
    _ ≤ (3*R)^3 := pow_le_pow_left₀ he₀.le heR _
    _ = _ := by ring
  have h216 : (216:ℝ) ≤ R^2 := (by norm_num : (216:ℝ) ≤ 16^2).trans
    (pow_le_pow_left₀ (by norm_num) hr _)
  have hpow : 216*R^3 ≤ R^5 := calc
    _ ≤ R^2*R^3 := mul_le_mul_of_nonneg_right h216 (by positivity)
    _ = _ := by ring
  have hbP : b₀ ≤ p*R^5 := calc
    _ ≤ 27*R^3 := hbUpper
    _ ≤ (1/8)*R^5 := by linarith only [hpow]
    _ ≤ _ := mul_le_mul_of_nonneg_right hp₁ (by positivity)
  have hratioLower : (R^5)⁻¹ ≤ p/b₀ := by
    apply (le_div_iff₀ hb₀).mpr
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ (by positivity)).mpr hbP
  have hLower := Real.log_le_log (inv_pos.mpr (show 0 < R^5 by positivity)) hratioLower
  rw [Real.log_inv, Real.log_pow] at hLower
  change |Real.log (p/b₀)| ≤ 5*Real.log R
  exact abs_le.mpr ⟨by linarith only [hLower],
    by linarith only [hUpper, Real.log_nonneg hR₁]⟩

private theorem optics_log_over_sqrt :
    Tendsto (fun x : ℝ => (1+Real.log x)/Real.sqrt x) atTop (𝓝 0) := by
  have hconst : Tendsto (fun x : ℝ => 1/x^(1/2:ℝ)) atTop (𝓝 0) := by
    refine (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    simp only [Real.rpow_neg hx, one_div]
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
  simpa only [← add_div, zero_add, Real.sqrt_eq_rpow] using hconst.add hlog

/-- The shutter derivative term tends to zero uniformly on the whole
window for every travel law with the specified mass bound. -/
theorem aperture_shut_small {F : Barrier} {E : Family F} {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ (s : Schedule), n ≤ s.floor → ∀ (b : Travel E s) (l : Tag),
      QG.Canonical.BH.valid s l →
      (∀ q, 0 ≤ lightSource b (total l) (prompt l) q) →
      Integrable (lightSource b (total l) (prompt l)) →
      (∫ q, lightSource b (total l) (prompt l) q) ≤ total l / M l - 0.97 →
      ∀ U v, U-v ∈ Icc (K l / 8) ((M l)^(5/2:ℝ)) →
        |deriv (apertureShut l) (U-v) * path b l U v| < ε := by
  obtain ⟨C, hC, hderiv⟩ := apertureShut_deriv_bound
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hT : Tendsto (fun j => (210*C)*((1+Real.log (r j))/Real.sqrt (r j))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (optics_log_over_sqrt.comp hr).const_mul (210*C)
  obtain ⟨n, hn⟩ := eventually_atTop.mp ((hr.eventually_ge_atTop 16).and
    ((tendsto_order.mp hT).2 ε hε))
  refine ⟨n, fun s hs b l hv hpos hi hmass U v hp => ?_⟩
  obtain ⟨hR, hsmall⟩ := hn l.1 (hs.trans hv.1)
  obtain ⟨hK, hKm, hme, _, her⟩ := optics_label_scales hv hR
  have hK₀ : 0 < K l := zero_lt_one.trans_le hK
  have hm₁ : 1 ≤ M l := hK.trans hKm
  have hm : 0 < M l := zero_lt_one.trans_le hm₁
  have he : 0 < total l := hm.trans_le hme
  have hp₀ : 0 < U-v := (show 0 < K l/8 by positivity).trans_le hp.1
  have hKP : K l ≤ (M l)^(5/2:ℝ) := hKm.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hm₁ (by norm_num : (1:ℝ) ≤ 5/2))
  have hnlog : 0 ≤ Real.log (r l.1) := Real.log_nonneg (by linarith only [hR])
  have hpath : |path b l U v| ≤ 21*(1+Real.log (r l.1)) := by
    have hbound := aperture_path_abs_bound he hm her hi hpos (by linarith only [hmass]) hp₀
    have hlog := optics_log_ratio_bound hv hR hp
    linarith only [hbound, hlog, hnlog]
  have hcut : |deriv (apertureShut l) (U-v)| ≤ 10*C/K l :=
    (hderiv l hK₀ hm _).trans (calc
      _ ≤ C*(8/K l+2/K l) := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) hK₀ hKP)) hC
      _ = _ := by ring)
  rw [abs_mul]
  calc
    _ ≤ (10*C/K l)*(21*(1+Real.log (r l.1))) :=
      mul_le_mul hcut hpath (abs_nonneg _) (by positivity)
    _ = (210*C)*((1+Real.log (r l.1))/Real.sqrt (r l.1)) := by unfold K; ring
    _ < ε := hsmall

/-- A single dyadic floor makes the derivative correction from the shut
window strictly smaller than the identity term. -/
theorem aperture_shut_margin {F : Barrier} {E : Family F} :
    ∃ n : ℕ, ∀ (s : Schedule), n ≤ s.floor → ∀ (b : Travel E s) (l : Tag),
      QG.Canonical.BH.valid s l →
      (∀ q, 0 ≤ lightSource b (total l) (prompt l) q) →
      Integrable (lightSource b (total l) (prompt l)) →
      (∫ q, lightSource b (total l) (prompt l) q) ≤ total l / M l - 0.97 →
      ∀ U v, U-v ∈ Icc (K l / 8) ((M l)^(5/2:ℝ)) →
        |deriv (apertureShut l) (U-v) * path b l U v| < 1 :=
  aperture_shut_small zero_lt_one

private theorem aperture_switch_unit {F : Barrier} {E : Family F} {s : Schedule}
    {b : Travel E s} {l : Tag} (y : QG.Canonical.Aperture.Optics b l) (x : ℝ) :
    y.η x ∈ Icc 0 1 := by
  have hlo := y.smooth.2.2.2.2.1 (min x 1) (min_le_right _ _)
  have hhi := y.smooth.2.2.2.2.2 (max x 2) (le_max_right _ _)
  have hmono := y.smooth.2.2.2.1
  exact ⟨by simpa only [hlo] using hmono (min_le_left x 1),
    by simpa only [hhi] using hmono (le_max_left x 2)⟩

/-- For all dates the actual shutter makes the aperture frequency
dilation uniformly close to one on high dyadic blocks. -/
theorem aperture_coordinate_distortion {F : Barrier} {E : Family F} {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ (s : Schedule), n ≤ s.floor → ∀ (b : Travel E s) (l : Tag),
      QG.Canonical.BH.valid s l →
      (∀ q, 0 ≤ lightSource b (total l) (prompt l) q) →
      Integrable (lightSource b (total l) (prompt l)) →
      (∫ q, lightSource b (total l) (prompt l) q) ≤ total l / M l - 0.97 →
      ∀ y : QG.Canonical.Aperture.Optics b l, y.shut = apertureShut l →
        ∀ U v, |deriv (y.coordinate U) v - 1| < ε := by
  obtain ⟨n, hn⟩ := aperture_shut_small (E := E) (show 0 < ε/2 by positivity)
  let A := max (16:ℝ) ((40/ε)^(2 : ℕ))
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hr.eventually_gt_atTop A)
  refine ⟨max n m, fun s hs b l hl hnn hi hmass y hshut U v => ?_⟩
  by_cases hv : U-v ∈ tsupport y.shut
  · have hp := y.window.1 hv
    have hR := hm l.1 ((le_max_right _ _).trans (hs.trans hl.1))
    dsimp [A] at hR
    obtain ⟨hK, hKm, hme, _, her⟩ := optics_label_scales hl
      ((le_max_left (16:ℝ) ((40/ε)^(2 : ℕ))).trans hR.le)
    have hK₀ : 0 < K l := zero_lt_one.trans_le hK
    have hm₁ : 1 ≤ M l := hK.trans hKm
    have hM : 0 < M l := zero_lt_one.trans_le hm₁
    have he : 0 < total l := hM.trans_le hme
    have hP : 0 < U-v := (by positivity : 0 < K l/8).trans_le hp.1
    have hz : K l ≤ (total l)^(5/2:ℝ)/M l := by
      apply hKm.trans
      apply (le_div_iff₀ hM).mpr
      calc
        M l*M l = (M l)^2 := by ring
        _ = (M l)^(2:ℝ) := (Real.rpow_natCast (M l) 2).symm
        _ ≤ (total l)^(2:ℝ) := Real.rpow_le_rpow hM.le hme (by norm_num)
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (hm₁.trans hme) (by norm_num)
    let z := (total l)^(5/2:ℝ)/M l
    have hJ : 0 ≤ ∫ q, lightSource b (total l) (prompt l) q := integral_nonneg hnn
    have hJ' : (∫ q, lightSource b (total l) (prompt l) q) ≤ 1 := by linarith
    have hpath := aperture_path_slope_bounds he hM hi hnn (by linarith [hmass]) hP
    have hP' : 1/(U-v) ≤ 8/K l := calc
      _ ≤ 1/(K l/8) := one_div_le_one_div_of_le (by positivity) hp.1
      _ = _ := by ring
    have hz' : 2/z ≤ 2/K l := div_le_div_of_nonneg_left (by norm_num) hK₀ hz
    have hLoss₀ : 0 ≤ QG.Canonical.Aperture.lossRate b l U v :=
      (one_div_pos.mpr hP).le.trans hpath.2.1
    have hLoss : QG.Canonical.Aperture.lossRate b l U v ≤ 20/K l := calc
      _ ≤ (2*total l/M l)*(1/(U-v)) + (2/z) * ∫ q, lightSource b (total l) (prompt l) q :=
        hpath.2.2
      _ ≤ (32/15)*(8/K l)+(2/K l)*1 := add_le_add
        (mul_le_mul (by rw [mul_div_assoc]; linarith only [her]) hP' (by positivity)
          (by norm_num)) (mul_le_mul hz' hJ' hJ (by positivity))
      _ ≤ _ := by
        field_simp [hK₀.ne']
        norm_num
    have hsmall : 20/K l < ε/2 := by
      have hgt : (40/ε)^(2 : ℕ) < r l.1 := (le_max_right (16:ℝ) ((40/ε)^(2 : ℕ))).trans_lt hR
      have hroot : 40/ε < K l := by
        unfold K
        exact (Real.lt_sqrt (by positivity)).2 hgt
      have hmul := (div_lt_iff₀ hε).1 hroot
      apply (div_lt_iff₀ hK₀).2
      linarith only [hmul]
    have hcut := hn s ((le_max_left _ _).trans hs) b l hl hnn hi hmass U v hp
    have hS : y.shut (U-v) ∈ Icc 0 1 := by
      rw [hshut]
      exact apertureOpticsWindow_bounds _ _ _ _ _
    have hη := aperture_switch_unit y (U/(M l)^(3/2:ℝ))
    have hη₂ : y.η (U/(M l)^(3/2:ℝ))^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hη.1 hη.2 2
    rw [aperture_coordinate_deriv y hpath.1, add_sub_cancel_left, abs_mul,
      abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) hη₂).trans_lt ?_
    refine (abs_add_le _ _).trans_lt ?_
    rw [hshut] at hS ⊢
    rw [abs_of_nonneg (mul_nonneg hS.1 hLoss₀)]
    have hProd := (mul_le_of_le_one_left hLoss₀ hS.2).trans (hLoss.trans hsmall.le)
    linarith only [hcut, hProd]
  · rw [aperture_coordinate_deriv_outside y hv, sub_self, abs_zero]
    exact hε

end QG.Scalar.Barriers
