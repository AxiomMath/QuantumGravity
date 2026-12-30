import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedStage
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Height powers in the ordered trial are absorbed by stage decay and the inverse width. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open Canonical.CellRegion Scattering
open private trialOrderedHeight trialOrderedBiasCorrection trialOrderedDamping trialOrderedGuard
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem height_stage_envelope {a : ℝ} (ha : 0 < a) {j : ℕ} (hj : 5 ≤ j) :
    let M := max 6 (Real.sqrt a)
    let e := Real.exp (-(1 / 2 : ℝ) * Real.sqrt (j : ℝ))
    |trialOrderedBiasCorrection j| ≤ M * e ∧ |trialOrderedDamping j| ≤ M * e ∧
      |trialOrderedGuard a j| ≤ M * e := by
  intro M e
  have hj₅ : 5 ≤ (j : ℝ) := by exact_mod_cast hj
  have hj₁ : 1 ≤ (j : ℝ) := by linarith only [hj₅]
  have htj : Real.sqrt (j : ℝ) ≤ (j : ℝ) := Real.sqrt_le_self_iff.mpr (Or.inr hj₁)
  have htBand : Real.sqrt (j : ℝ) ≤ (j : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hj₁ (by norm_num)
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hM₁ : 1 ≤ M := (by norm_num : (1 : ℝ) ≤ 6).trans (le_max_left _ _)
  have hInv : Real.exp (-(j : ℝ)) ≤ 6⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by norm_num)
      (by linarith only [Real.add_one_le_exp (j : ℝ), hj₅])
  have hDen : 1 / 2 ≤ 1 - 3 * Real.exp (-(j : ℝ)) := by linarith only [hInv]
  have hDen₀ : 0 < 1 - 3 * Real.exp (-(j : ℝ)) := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hDen
  constructor
  · calc
      _ ≤ 6 * Real.exp (-(j : ℝ)) := by
        unfold trialOrderedBiasCorrection
        rw [abs_of_nonneg (div_nonneg (by positivity) hDen₀.le), div_le_iff₀ hDen₀]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hDen) (Real.exp_pos (-(j : ℝ))).le]
      _ ≤ 6 * e := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [htj, Real.sqrt_nonneg (j : ℝ)])) (by norm_num)
      _ ≤ M * e := mul_le_mul_of_nonneg_right (le_max_left _ _) he
  constructor
  · calc
      _ ≤ e := by
        rw [trialOrderedDamping, bandScale, ← Real.exp_nat_mul, ← Real.exp_neg,
          abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        have hBand₀ : 0 ≤ (j : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg j) _
        norm_num
        linarith only [htBand, hBand₀]
      _ ≤ M * e := le_mul_of_one_le_left he hM₁
  · rw [trialOrderedGuard, abs_of_nonneg (mul_nonneg (Real.sqrt_pos.mpr ha).le (Real.exp_pos _).le)]
    calc
      _ ≤ Real.sqrt a * e := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [htj])) (Real.sqrt_nonneg _)
      _ ≤ M * e := mul_le_mul_of_nonneg_right (le_max_right _ _) he

private theorem height_stage_price_scaled {a : ℝ} (ha : 0 < a) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ b : ℝ, 1 ≤ b → b ≤ (j : ℝ) ^ 18 →
      let h := trialOrderedHeight b
      h ^ N * |trialOrderedBiasCorrection j| ≤ ε * (j : ℝ)⁻¹ ∧
      h ^ N * |trialOrderedDamping j| ≤ ε * (j : ℝ)⁻¹ ∧
      h ^ N * |trialOrderedGuard a j| ≤ ε * (j : ℝ)⁻¹ := by
  let M := max 6 (Real.sqrt a)
  let t (j : ℕ) := Real.sqrt (j : ℝ)
  let P : ℕ := 2 * (18 * N + 1)
  have hTop : Tendsto t atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hDecay : Tendsto (fun j => (4 : ℝ) ^ N * M *
      (t j ^ P * Real.exp (-(1 / 2 : ℝ) * t j))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (P : ℝ) (1 / 2) (by norm_num)).comp hTop
    simpa only [Function.comp_def, Real.rpow_natCast, mul_zero] using h.const_mul ((4 : ℝ) ^ N * M)
  filter_upwards [eventually_ge_atTop (5 : ℕ), hDecay.eventually_lt_const hε] with j hj hSmall
  intro b hb hb' h
  have hj₅ : 5 ≤ (j : ℝ) := by exact_mod_cast hj
  have hj₁ : 1 ≤ (j : ℝ) := by linarith only [hj₅]
  have hj₀ : 0 < (j : ℝ) := zero_lt_one.trans_le hj₁
  have ht : t j ^ 2 = (j : ℝ) := Real.sq_sqrt hj₀.le
  have hj18 : 1 ≤ (j : ℝ) ^ 18 := one_le_pow₀ hj₁
  have hh₀ : 0 ≤ h := (by norm_num : (0 : ℝ) ≤ 4).trans (le_max_left _ _)
  have hh : h ≤ 4 * (j : ℝ) ^ 18 := by
    apply max_le (by linarith only [hj18])
    have hLog := Real.log_le_sub_one_of_pos (show 0 < 2 + b by linarith only [hb])
    linarith only [hLog, hb', hj18]
  have hM : 0 ≤ M := (by norm_num : (0 : ℝ) ≤ 6).trans (le_max_left _ _)
  have hPrice {z : ℝ} (hz : |z| ≤ M * Real.exp (-(1 / 2 : ℝ) * t j)) :
      h ^ N * |z| ≤ ε * (j : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hj₀).mpr
    calc
      _ ≤ ((4 * (j : ℝ) ^ 18) ^ N * (M * Real.exp (-(1 / 2 : ℝ) * t j))) * (j : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ hh₀ hh N) hz (abs_nonneg _) (by positivity)) hj₀.le
      _ = (4 : ℝ) ^ N * M * (t j ^ P * Real.exp (-(1 / 2 : ℝ) * t j)) := by
        rw [mul_pow, ← pow_mul (j : ℝ) 18 N, show P = 2 * (18 * N + 1) from rfl,
          pow_mul (t j) 2 (18 * N + 1), ht, pow_add, pow_one]
        ring
      _ ≤ ε := hSmall.le
  obtain ⟨hBias, hDamp, hGuard⟩ := height_stage_envelope ha hj
  exact ⟨hPrice hBias, hPrice hDamp, hPrice hGuard⟩

/-- Each of the three stage parameters absorbs any fixed height power,
uniformly for widths between one and the stage's eighteenth power. -/
theorem high_height_stage_price {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ b : ℝ, 1 ≤ b → b ≤ (j : ℝ) ^ 18 →
      let h := trialOrderedHeight b
      h ^ N * |trialOrderedBiasCorrection j| ≤ (j : ℝ)⁻¹ ∧
      h ^ N * |trialOrderedDamping j| ≤ (j : ℝ)⁻¹ ∧
      h ^ N * |trialOrderedGuard a j| ≤ (j : ℝ)⁻¹ := by
  filter_upwards [height_stage_price_scaled ha N zero_lt_one] with j hj
  intro b hb hb'
  simpa only [one_mul] using hj b hb hb'

/-- The inverse width absorbs every fixed height power with one further
inverse height to spare, with a constant depending only on the power. -/
theorem high_height_inverse_price (N : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ b : ℝ, 1 ≤ b →
      let h := trialOrderedHeight b
      h ^ N * b⁻¹ ≤ B / h := by
  let B := max ((4 : ℝ) ^ (N + 1)) (3 * ((N + 1).factorial : ℝ))
  have hB : 0 < B := (pow_pos (by norm_num : (0 : ℝ) < 4) _).trans_le (le_max_left _ _)
  refine ⟨B, hB, ?_⟩
  intro b hb h
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hh₀ : 0 < h := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _)
  have hPower : h ^ (N + 1) ≤ B * b := by
    by_cases hLog : Real.log (2 + b) ≤ 4
    · dsimp only [h]
      rw [trialOrderedHeight, max_eq_left hLog]
      exact (le_max_left _ _).trans (le_mul_of_one_le_right hB.le hb)
    · have hLog₀ : 0 ≤ Real.log (2 + b) := by linarith only [le_of_not_ge hLog]
      have hFac : 0 < ((N + 1).factorial : ℝ) := by positivity
      have hExp := (div_le_iff₀ hFac).mp
        (Real.pow_div_factorial_le_exp (Real.log (2 + b)) hLog₀ (N + 1))
      rw [Real.exp_log (by linarith only [hb])] at hExp
      dsimp only [h]
      rw [trialOrderedHeight, max_eq_right (le_of_not_ge hLog)]
      calc
        _ ≤ (2 + b) * ((N + 1).factorial : ℝ) := hExp
        _ ≤ (3 * ((N + 1).factorial : ℝ)) * b := by
          rw [mul_right_comm]
          exact mul_le_mul_of_nonneg_right (by linarith only [hb]) hFac.le
        _ ≤ B * b := mul_le_mul_of_nonneg_right (le_max_right _ _) hb₀.le
  rw [← div_eq_mul_inv]
  apply (div_le_div_iff₀ hb₀ hh₀).mpr
  rwa [← pow_succ]

private theorem reciprocal_price_of_clock {A K r s d : ℝ} (hA : 0 < A) (hK : 0 < K)
    (hr : 0 < r) (hd : 0 < d) (hClock : A ≤ s * d ^ 2) (hScale : s ≤ K * r ^ 2) :
    Real.sqrt (A / K) * r⁻¹ ≤ d := by
  rw [← div_eq_mul_inv, div_le_iff₀ hr, mul_comm d r]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hr.le hd.le)).mp
  rw [Real.sq_sqrt (div_nonneg hA.le hK.le), div_le_iff₀ hK]
  calc
    _ ≤ s * d ^ 2 := hClock
    _ ≤ (K * r ^ 2) * d ^ 2 := mul_le_mul_of_nonneg_right hScale (sq_nonneg d)
    _ = _ := by ring

/-- The same constant bounds all three height-weighted stage parameters
and, under the height bound on the clock, the height-weighted inverse width.
The unweighted stage bias parameter is at most the weak scale itself. -/
theorem high_height_price {a A K : ℝ} (ha : 0 < a) (hA : 0 < A) (hK : 0 < K) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ b : ℝ, 1 ≤ b → b ≤ (j : ℝ) ^ 18 →
      ∀ {s d : ℝ}, 1 ≤ s → 0 < d → A ≤ s * d ^ 2 → s ≤ K * (j : ℝ) ^ 2 →
        let h := trialOrderedHeight b
        h ^ N * |trialOrderedBiasCorrection j| ≤ C * d ∧
        h ^ N * |trialOrderedDamping j| ≤ C * d ∧
        h ^ N * |trialOrderedGuard a j| ≤ C * d ∧
        (s ≤ K * h ^ 2 → h ^ N * b⁻¹ ≤ C * d) ∧ trialOrderedStageBeta a j ≤ d := by
  let E := Real.sqrt (A / K)
  have hE : 0 < E := Real.sqrt_pos.mpr (div_pos hA hK)
  obtain ⟨B, hB, hWidth⟩ := high_height_inverse_price N
  let C := max 1 (B / E)
  have hC₁ : 1 ≤ C := le_max_left _ _
  refine ⟨C, zero_lt_one.trans_le hC₁, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), height_stage_price_scaled ha N hE] with j hj hStage
  intro b hb hb' s d _hs hd hClock hStageScale h
  have hj₀ : 0 < (j : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hj)
  have hh : 1 ≤ h := (by norm_num : (1 : ℝ) ≤ 4).trans (le_max_left _ _)
  have hjPrice := reciprocal_price_of_clock hA hK hj₀ hd hClock hStageScale
  obtain ⟨hBias, hDamp, hGuard⟩ := hStage b hb hb'
  have hdC : d ≤ C * d := le_mul_of_one_le_left hd.le hC₁
  refine ⟨hBias.trans (hjPrice.trans hdC), hDamp.trans (hjPrice.trans hdC),
    hGuard.trans (hjPrice.trans hdC), ?_, ?_⟩
  · intro hHeightScale
    have hhPrice := reciprocal_price_of_clock hA hK (zero_lt_one.trans_le hh) hd hClock hHeightScale
    calc
      _ ≤ B / h := hWidth b hb
      _ = (B / E) * (E * h⁻¹) := by
        rw [div_eq_mul_inv B h, ← mul_assoc, div_mul_cancel₀ _ hE.ne']
      _ ≤ (B / E) * d := mul_le_mul_of_nonneg_left hhPrice (div_nonneg hB.le hE.le)
      _ ≤ C * d := mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le
  · have hGuard₀ : 0 ≤ trialOrderedGuard a j := mul_nonneg (Real.sqrt_pos.mpr ha).le (Real.exp_pos _).le
    calc
      trialOrderedStageBeta a j = |trialOrderedGuard a j| := (abs_of_nonneg hGuard₀).symm
      _ ≤ h ^ N * |trialOrderedGuard a j| := le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hh)
      _ ≤ d := hGuard.trans hjPrice

end QG.Scalar.Fields
