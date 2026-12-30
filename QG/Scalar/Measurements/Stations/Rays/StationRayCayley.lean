import QG.Scalar.Measurements.Area.Traces.RadialEnergy
import QG.Scalar.Measurements.Area.Traces.ModeRadial

/-! The terminal moment identity for the radial station price. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace QG.Scalar.Measurements.Stations

open Area.Cone
open private moment terminalMoment scaledMoment RadialEnergyData.momentInt integrableOn_ray
  scaledMoment_hasDerivAt terminalMoment_bound
  from QG.Scalar.Measurements.Area.Traces.RadialEnergy

set_option autoImplicit false

private theorem stationRay_scaledMoment_zero (k : ℕ) {f : ℝ → ℝ} {r : ℝ}
    (hOff : ∀ t > r, f t = 0) : scaledMoment k f r = 0 := by
  have h : (∫ t in Ioi r, moment k f t) = ∫ _ in Ioi r, (0 : ℝ) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp [moment, hOff t ht]
  simp [scaledMoment, terminalMoment, h]

private theorem stationRay_scaledMoment_norm_le {k : ℕ} {f : ℝ → ℝ}
    (hf : RadialEnergyData k f) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    ‖scaledMoment k f r‖ ≤ ∫ t in Ioi (0 : ℝ), ‖moment k f t‖ := by
  rw [scaledMoment, norm_mul, Real.norm_of_nonneg (pow_nonneg hr _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr hr₁)).trans
    (terminalMoment_bound (RadialEnergyData.momentInt hf) hr)

private theorem stationRay_residual_intervalIntegrable {k : ℕ} {f : ℝ → ℝ}
    (hf : RadialEnergyData k f) {d : ℝ} (hd : 0 < d) (hOff : ∀ r > d, f r = 0) :
    IntervalIntegrable (fun r => (f r - (k : ℝ) * scaledMoment k f r)^2) volume 0 d := by
  obtain ⟨a, ha, C, hC, hTip⟩ := hf.tip
  let M := ∫ t in Ioi (0 : ℝ), ‖moment k f t‖
  have hP : ContinuousOn (scaledMoment k f) (Ioi 0) :=
    fun r hr => (scaledMoment_hasDerivAt hf.smooth.continuousOn (RadialEnergyData.momentInt hf) hr).continuousAt.continuousWithinAt
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le).2
  refine (integrableOn_ray (a := min a (min 1 d)) (b := d) (C := (C + (k : ℝ) * M)^2)
    (D := 0) (s := -2) (lt_min ha (lt_min zero_lt_one hd))
    ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    ((hf.smooth.continuousOn.sub (continuousOn_const.mul hP)).pow 2) ?_ ?_).mono_set
    Ioc_subset_Ioi_self
  · intro r hr
    have hr₁ : r ≤ 1 := hr.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hfB := (hTip r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩).trans
      (mul_le_of_le_one_right hC (pow_le_one₀ hr.1.le hr₁))
    have hPB := stationRay_scaledMoment_norm_le hf hr.1.le hr₁
    change ‖(f r - (k : ℝ) * scaledMoment k f r)^2‖ ≤ (C + (k : ℝ) * M)^2
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    calc
      ‖f r - (k : ℝ) * scaledMoment k f r‖ ≤ ‖f r‖ + ‖(k : ℝ) * scaledMoment k f r‖ :=
        norm_sub_le _ _
      _ ≤ C + (k : ℝ) * M := by
        rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg k)]
        exact add_le_add hfB (mul_le_mul_of_nonneg_left hPB (Nat.cast_nonneg k))
  · intro r hr
    simp [hOff r hr, stationRay_scaledMoment_zero k (fun t ht => hOff t (hr.trans ht))]

/-- One lowering step preserves the radial price after subtraction of the
degree-weighted terminal moments on the two sides. -/
theorem stationRayCayley (n : ℕ) {f : ℝ → ℝ} (hf : RadialEnergyData (n+1) f)
    {d : ℝ} (hd : 0 < d) (hOff : ∀ r > d, f r = 0) :
    (∫ r in (0:ℝ)..d, (lower (n+1) f r - (n:ℝ)*scaledMoment n (lower (n+1) f) r)^2) =
    (∫ r in (0:ℝ)..d, (f r - ((n:ℝ)+1)*scaledMoment (n+1) f r)^2) := by
  let g := lower (n+1) f
  let P := scaledMoment (n+1) f
  let Q := scaledMoment n g
  let a : ℝ := (n : ℝ) + 1
  let c : ℝ := 2*(n : ℝ) + 1
  let W (r : ℝ) := a * P r + (n : ℝ) * Q r
  let B (r : ℝ) := r * (W r)^2 / c
  let L (r : ℝ) := (g r - (n : ℝ) * Q r)^2
  let R (r : ℝ) := (f r - a * P r)^2
  have hc : 0 < c := by dsimp [c]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hg : RadialEnergyData n g := by
    simpa [g] using hf.lower (Nat.succ_pos n)
  have hgOff (r : ℝ) (hr : d < r) : g r = 0 :=
    lower_zero_above (n+1) (Nat.succ_pos n) hd.le hOff hr
  have hgEq (r : ℝ) (hr : 0 < r) : g r = f r - 2*a*P r := by
    change lower (n+1) f r = _
    rw [lower_eq (n+1) (Nat.succ_pos n) f hr]
    simp only [a, P, scaledMoment, terminalMoment, moment, Nat.cast_add, Nat.cast_one]
    ring
  have hL : IntervalIntegrable L volume 0 d :=
    stationRay_residual_intervalIntegrable hg hd hgOff
  have hR : IntervalIntegrable R volume 0 d := by
    simpa only [R, P, a, Nat.cast_add, Nat.cast_one] using
      stationRay_residual_intervalIntegrable hf hd hOff
  have hD (r : ℝ) (hr : 0 < r) : HasDerivAt B (L r - R r) r := by
    have hP : HasDerivAt P ((a * P r - f r) / r) r := by
      simpa only [P, a, Nat.cast_add, Nat.cast_one] using
        scaledMoment_hasDerivAt hf.smooth.continuousOn (RadialEnergyData.momentInt hf) hr
    have hQ : HasDerivAt Q (((n : ℝ) * Q r - g r) / r) r :=
      scaledMoment_hasDerivAt hg.smooth.continuousOn (RadialEnergyData.momentInt hg) hr
    have hW := (hP.const_mul a).add (hQ.const_mul (n : ℝ))
    apply (((hasDerivAt_id' r).mul (hW.pow 2)).div_const c).congr_deriv
    dsimp only [L, R, id_eq, Pi.pow_apply, Pi.add_apply]
    rw [hgEq r hr]
    field_simp [hr.ne', hc.ne']
    dsimp only [a, c]
    ring
  have hEnd : B d = 0 := by
    have hP : P d = 0 := stationRay_scaledMoment_zero (n+1) hOff
    have hQ : Q d = 0 := stationRay_scaledMoment_zero n hgOff
    simp [B, W, hP, hQ]
  have hRight : Tendsto B (𝓝[<] d) (𝓝 0) := by
    simpa only [hEnd] using (hD d hd).continuousAt.continuousWithinAt.tendsto
  let M := a * (∫ t in Ioi (0 : ℝ), ‖moment (n+1) f t‖) +
    (n : ℝ) * (∫ t in Ioi (0 : ℝ), ‖moment n g t‖)
  have hLeft : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hBound : Tendsto (fun r : ℝ => r * M^2 / c) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hCont : Continuous (fun r : ℝ => r * M^2 / c) :=
        (continuous_id.mul continuous_const).div_const c
      simpa only [zero_mul, zero_div] using
        (hCont.continuousAt (x := 0) |>.continuousWithinAt (s := Ioi 0) |>.tendsto)
    refine squeeze_zero' ?_ ?_ hBound
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hr
      exact div_nonneg (mul_nonneg hr.1.le (sq_nonneg _)) hc.le
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hr
      have hW : ‖W r‖ ≤ M := by
        calc
          ‖W r‖ ≤ ‖a * P r‖ + ‖(n : ℝ) * Q r‖ := norm_add_le _ _
          _ ≤ M := by
            rw [norm_mul, norm_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg (Nat.cast_nonneg n)]
            exact add_le_add
              (mul_le_mul_of_nonneg_left (stationRay_scaledMoment_norm_le hf hr.1.le hr.2.le) ha)
              (mul_le_mul_of_nonneg_left (stationRay_scaledMoment_norm_le hg hr.1.le hr.2.le)
                (Nat.cast_nonneg n))
      have hSq : (W r)^2 ≤ M^2 := by
        simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hW 2
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq hr.1.le) hc.le
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hd
    (fun r hr => hD r hr.1) (hL.sub hR) hLeft hRight
  rw [intervalIntegral.integral_sub hL hR, sub_self] at h
  exact sub_eq_zero.mp h

end QG.Scalar.Measurements.Stations
