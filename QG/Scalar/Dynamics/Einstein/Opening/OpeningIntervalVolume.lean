import QG.Canonical.RadialDelay
import QG.Scalar.Integration.Propagation.RegisteredSpatialAnnulus
import QG.Scalar.Fields.Operators.MomentumFlights
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveValue

/-! The thin leg-energy intervals of `sp:II:dy:moving`, have small Lebesgue volume and a
corresponding restricted amplitude norm. -/

noncomputable section

open Filter MeasureTheory Metric Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open Canonical.RadialDelay (legEnergy)
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private calibration_normAmp_sq from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveValue

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- For fixed positive physical constants, the volume bound is uniform in
both endpoints of the thin interval. -/
theorem opening_interval_volume (c : Constants) :
    ∀ᶠ L : ℝ in atTop, ∀ lo hi : ℝ, 0 ≤ lo → lo ≤ hi → hi ≤ L^(1/100 : ℝ) →
      hi - lo ≤ L^(-1/3 : ℝ) →
      let S := (legEnergy c) ⁻¹' Icc lo hi
      volume S < ⊤ ∧ volume.real S ≤ L^(-3/10 : ℝ) := by
  let d := c.mass / c.hbar
  let K := (Real.pi * 4 / 3) * d^3 * 3
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hd : 0 < d := div_pos hm c.quantum
  have hπ : 0 ≤ Real.pi * 4 / 3 := by positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/75)).eventually_ge_atTop K]
    with L hL hLarge lo hi hlo hOrder hTop hWidth
  have hhi := hlo.trans hOrder
  have hdlo := mul_nonneg hd.le hlo
  have hdhi := mul_nonneg hd.le hhi
  have hEq : (legEnergy c) ⁻¹' Icc lo hi =
      closedBall (0 : Space3) (d * hi) \ ball 0 (d * lo) := by
    ext k
    have hScale : d * legEnergy c k = ‖k‖ := by
      dsimp only [d, legEnergy]
      field_simp [hm.ne', c.quantum.ne']
    simp only [mem_preimage, mem_Icc, Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt]
    rw [← hScale, mul_le_mul_iff_right₀ hd, mul_le_mul_iff_right₀ hd]
    exact and_comm
  have hOrder' := mul_le_mul_of_nonneg_left hOrder hd.le
  have hSub : ball (0 : Space3) (d * lo) ⊆ closedBall 0 (d * hi) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hOrder')
  dsimp only
  rw [hEq]
  refine ⟨(measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top, ?_⟩
  rw [measureReal_sdiff hSub measurableSet_ball measure_closedBall_lt_top.ne,
    measureReal_def, measureReal_def, EuclideanSpace.volume_closedBall_fin_three,
    EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal hdhi,
    ENNReal.toReal_ofReal hdlo, ENNReal.toReal_ofReal hπ, ← sub_mul]
  have hSquare : hi^2 + hi*lo + lo^2 ≤ 3 * (L^(1/100 : ℝ))^2 := by
    have hLow := hOrder.trans hTop
    calc
      _ ≤ (L^(1/100 : ℝ))^2 + L^(1/100 : ℝ) * L^(1/100 : ℝ) + (L^(1/100 : ℝ))^2 :=
        add_le_add (add_le_add (pow_le_pow_left₀ hhi hTop 2)
          (mul_le_mul hTop hLow hlo (hhi.trans hTop))) (pow_le_pow_left₀ hlo hLow 2)
      _ = _ := by ring
  calc
    _ = ((Real.pi * 4 / 3) * d^3) * ((hi - lo) * (hi^2 + hi*lo + lo^2)) := by ring
    _ ≤ ((Real.pi * 4 / 3) * d^3) * (L^(-1/3 : ℝ) * (3 * (L^(1/100 : ℝ))^2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hWidth hSquare (by positivity) (Real.rpow_nonneg hL.le _)) (by positivity)
    _ = K * L^(-47/150 : ℝ) := by
      rw [← Real.rpow_mul_natCast hL.le, show (1/100 : ℝ) * (2 : ℕ) = 1/50 by norm_num]
      rw [show (-47/150 : ℝ) = -1/3 + 1/50 by norm_num, Real.rpow_add hL]
      dsimp only [K]
      ring
    _ ≤ L^(1/75 : ℝ) * L^(-47/150 : ℝ) :=
      mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hL.le _)
    _ = L^(-3/10 : ℝ) := by rw [← Real.rpow_add hL]; norm_num

/-- An almost-everywhere componentwise bound on the thin interval gives
an ordinary amplitude norm bound with a uniform power of the scale. -/
theorem opening_interval_norm (c : Constants) :
    ∀ᶠ L : ℝ in atTop, ∀ lo hi : ℝ, 0 ≤ lo → lo ≤ hi → hi ≤ L^(1/100 : ℝ) →
      hi - lo ≤ L^(-1/3 : ℝ) →
      let S := (legEnergy c) ⁻¹' Icc lo hi
      ∀ {y : Amp} {A : ℝ}, Amplitude y → 0 ≤ A →
        (∀ᵐ k ∂volume, k ∈ S → ∀ i, ‖y k i‖ ≤ A) →
        normAmp (S.indicator y) ≤ L^(-1/7 : ℝ) * A := by
  let D : ℝ := Fintype.card Component
  filter_upwards [opening_interval_volume c, eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/70)).eventually_ge_atTop D]
    with L hV hL hCard lo hi hlo hOrder hTop hWidth
  let S := (legEnergy c) ⁻¹' Icc lo hi
  obtain ⟨hFin, hVol⟩ : volume S < ⊤ ∧ volume.real S ≤ L^(-3/10 : ℝ) :=
    hV lo hi hlo hOrder hTop hWidth
  dsimp only
  intro y A hy hA hBound
  have hS : MeasurableSet S := measurableSet_Icc.preimage (by unfold legEnergy; fun_prop)
  have hComponent (i : Component) :
      ∫ k, ‖S.indicator y k i‖^2 ≤ A^2 * volume.real S := by
    have hIndicator : (fun k => ‖S.indicator y k i‖^2) =
        S.indicator (fun k => ‖y k i‖^2) := by
      funext k
      by_cases hk : k ∈ S <;> simp [hk]
    rw [hIndicator, integral_indicator hS,
      ← Real.norm_of_nonneg (integral_nonneg (fun k => sq_nonneg ‖y k i‖))]
    apply norm_setIntegral_le_of_norm_le_const_ae' hFin
    filter_upwards [hBound] with k hk hm
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hk hm i) 2
  change normAmp (S.indicator y) ≤ _
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.rpow_nonneg hL.le _) hA)).mp
  calc
    normAmp (S.indicator y)^2 ≤ D * (A^2 * volume.real S) := by
      rw [calibration_normAmp_sq (amplitude_indicator hy hS)]
      simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, D] using
        (Finset.sum_le_sum (s := (Finset.univ : Finset Component)) fun i _ => hComponent i)
    _ = (D * volume.real S) * A^2 := by ring
    _ ≤ (L^(1/70 : ℝ) * L^(-3/10 : ℝ)) * A^2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hCard hVol measureReal_nonneg (Real.rpow_nonneg hL.le _)) (sq_nonneg _)
    _ = (L^(-1/7 : ℝ) * A)^2 := by
      rw [mul_pow, ← Real.rpow_mul_natCast hL.le, ← Real.rpow_add hL]
      congr 2
      norm_num

end QG.Scalar.Dynamics.Einstein
