import QG.Scalar.Dynamics.Radiation.Shares.BroadShareCost
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadShareThreshold
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJetEnergy

/-! The shared cutoff controls the label price and preserves quadratic
smallness when passing to energy coordinates. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Einstein
open Canonical.RadialDelay (Windows)
open QG.Scalar.Laboratory (newton_energy_label)
open private amplitude_of_ae_eq normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private bare_norm_le_weighted from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private centre_bound_congr from QG.Scalar.Dynamics.Radiation.Counting.LargeClassicalReturn

set_option autoImplicit false

/-- The squared share price times the signal tends to zero at either side
of the stage-dependent threshold. -/
theorem broad_share_rate {W : Windows} {δ a : ℝ} {L b : ℕ → ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (hs : SmallSignal L b) :
    Tendsto (fun n => (broadShareCost W δ a L b n)^2 * |b n|) atTop (𝓝 0) := by
  let s (n : ℕ) := broadShareStage W (L n)
  have hStage : Tendsto s atTop atTop := (broad_share_stage_top W).comp hs.1
  have hAbs : Tendsto (fun n => |b n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using (tendsto_nhds_of_tendsto_nhdsWithin hs.2).abs
  have hDecay : Tendsto (fun n => 4 * (s n)^(-1/64:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_div, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/64)).comp hStage).const_mul 4
  have hUpper : Tendsto (fun n => |b n| + 4 * (s n)^(-1/64:ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero] using hAbs.add hDecay
  refine squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))
    ?_ hUpper
  filter_upwards [hs.1.eventually (broad_share_zero (W := W) hδ ha),
    hStage.eventually_ge_atTop 1] with n hZero hs₁
  have hs₀ : 0 < s n := zero_lt_one.trans_le hs₁
  by_cases h : (s n)^(-1/32:ℝ) < |b n|
  · rw [broadShareCost, hZero h, zero_mul, add_zero, one_pow, one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.rpow_nonneg hs₀.le _))
  · have hPower : 1 ≤ (s n)^(1/128:ℝ) := Real.one_le_rpow hs₁ (by norm_num)
    have hCost : broadShareCost W δ a L b n ≤ 2*(s n)^(1/128:ℝ) := calc
      _ ≤ 1 + (s n)^(1/128:ℝ) := by
        unfold broadShareCost
        exact add_le_add le_rfl
          (mul_le_of_le_one_left (Real.rpow_nonneg hs₀.le _)
            (broad_share_unit W δ a (L n) (b n)).2)
      _ ≤ _ := by linarith only [hPower]
    have hCost₀ := zero_le_one.trans (broad_share_cost W δ a L b n)
    calc
      _ ≤ (2*(s n)^(1/128:ℝ))^2 * (s n)^(-1/32:ℝ) :=
        mul_le_mul (pow_le_pow_left₀ hCost₀ hCost 2) (le_of_not_gt h) (abs_nonneg _) (sq_nonneg _)
      _ = 4 * (s n)^(-1/64:ℝ) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hs₀.le, mul_assoc, ← Real.rpow_add hs₀]
        norm_num
      _ ≤ _ := le_add_of_nonneg_left (abs_nonneg _)

/-- A remainder that is small relative to the quadratic scale in every
weighted amplitude norm retains that scale in energy coordinates. -/
theorem broad_small_energy {c : Constants} {b : ℕ → ℝ} {y v u : ℕ → Amp}
    (hy : BroadSmall b (fun n => y n - (b n)^2 • v n))
    (he : ∀ᶠ n in atTop, toEnergy c (v n) =ᵐ[volume] u n) :
    ∀ m, ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      let δ := toEnergy c (y n) - (b n)^2 • u n
      Amplitude (toAmp c δ) ∧ X m δ ∧
        normAmp (toAmp c δ) + xNorm m δ ≤ (b n)^2*η n := by
  intro m
  let r (n : ℕ) := y n - (b n)^2 • v n
  let d (n : ℕ) := normAmp (weightAmp (labelWeight (m+1)) (r n))
  let ε (n : ℕ) := d n / (b n)^2
  have hε : Tendsto ε atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun e he => ?_
    filter_upwards [hy.small (m+1) (e/2) (half_pos he)] with n hn
    have hε₀ : 0 ≤ ε n := div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    have hSmall : ε n ≤ e/2 := by
      by_cases hb : b n = 0
      · simpa [ε, hb] using (half_pos he).le
      · exact (div_le_iff₀ (sq_pos_of_ne_zero hb)).2 hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hε₀]
    exact hSmall.trans_lt (half_lt_self he)
  let K := 1 + Real.sqrt c.hbar
  have hK : 0 ≤ K := add_nonneg zero_le_one (Real.sqrt_nonneg _)
  refine ⟨fun n => K * ε n, by simpa only [mul_zero] using hε.const_mul K, ?_⟩
  filter_upwards [he, hy.small (m+1) 1 zero_lt_one] with n hn hSmall
  intro δ
  have hd : d n ≤ (b n)^2 * ε n := by
    by_cases hb : b n = 0
    · change d n ≤ 1 * (b n)^2 at hSmall
      simpa only [hb, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, zero_mul] using hSmall
    · dsimp only [ε]
      rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero 2 hb)]
  have hEq : toEnergy c (r n) =ᵐ[volume] δ := by
    filter_upwards [hn] with k hk
    change toEnergy c (r n) k = toEnergy c (y n) k - (b n)^2 • u n k
    rw [← hk]
    simp only [r, toEnergy, weightedAmp, Pi.sub_apply, Pi.smul_apply, smul_sub]
    rw [smul_comm (Real.sqrt (c.hbar * ‖k‖)) ((b n)^2)]
  have hRound := toAmp_toEnergy c (r n)
  have hAmp : Amplitude (r n) := hy.valid n
  have hWeighted := hy.weighted n (m+1)
  have hEnergy := newton_energy_label c m hAmp hWeighted
  refine centre_bound_congr m hEq ⟨amplitude_of_ae_eq hAmp hRound.symm, hEnergy.1, ?_⟩
  rw [normAmp_ae_eq hRound]
  calc
    _ ≤ d n + Real.sqrt c.hbar * d n :=
      add_le_add (bare_norm_le_weighted hAmp (m+1) hWeighted) hEnergy.2
    _ = K * d n := by dsimp only [K]; ring
    _ ≤ K * ((b n)^2 * ε n) := mul_le_mul_of_nonneg_left hd hK
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
