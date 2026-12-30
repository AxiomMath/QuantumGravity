import QG.Scalar.Dynamics.Radiation.Shares.BroadShareStage
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadSoftPlateau

/-! The share vanishes above the strength threshold, while below it the
affine profile is strictly in its plateau on comparable stages. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering QG.Spectral
open Canonical.RadialDelay (Windows)
open private logTransition_right logArgument logFactor_eq
  from QG.Scalar.Fields.Newton.Profiles.NewtonProfileJets
open private broad_profile_weighted_square
  from QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadSoftPlateau

set_option autoImplicit false

/-- Above the strength threshold the logarithmic profile is on its zero plateau. -/
theorem broad_share_zero {W : Windows} {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ l : ℝ in atTop, ∀ {b : ℝ}, (broadShareStage W l)^(-1/32:ℝ) < |b| →
      broadShare W δ a l b = 0 := by
  have hStage := broad_share_stage_top W
  have hPower : Tendsto (fun l => (broadShareStage W l)^(3/16:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/16)).comp hStage
  filter_upwards [hStage.eventually_ge_atTop 2, hPower.eventually_ge_atTop (δ^2/a)]
    with l hl hLarge b hb
  let s := broadShareStage W l
  have hs₁ : 1 < s := (by norm_num : (1:ℝ) < 2).trans_le hl
  have hs := zero_lt_one.trans hs₁
  have hδ₂ := pow_pos hδ 2
  have hPow : s^(-1/16:ℝ) ≤ b^2 := calc
    _ = (s^(-1/32:ℝ))^2 := by rw [← Real.rpow_mul_natCast hs.le]; norm_num
    _ ≤ |b|^2 := pow_le_pow_left₀ (Real.rpow_nonneg hs.le _) hb.le _
    _ = _ := sq_abs _
  have hb₂ := (Real.rpow_pos_of_pos hs _).trans_le hPow
  have hLarge' : δ^2 ≤ a*s^(3/16:ℝ) := by
    simpa only [mul_comm a] using (div_le_iff₀ ha).1 hLarge
  have hLow : δ^2*s^(-1/4:ℝ) ≤ a*b^2 := calc
    _ ≤ (a*s^(3/16:ℝ))*s^(-1/4:ℝ) :=
      mul_le_mul_of_nonneg_right hLarge' (Real.rpow_nonneg hs.le _)
    _ = a*s^(-1/16:ℝ) := by rw [mul_assoc, ← Real.rpow_add hs]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hPow ha.le
  have hRatio : s^(-1/4:ℝ) ≤ a*b^2/δ^2 :=
    (le_div_iff₀ hδ₂).2 (by simpa only [mul_comm (s^(-1/4:ℝ))] using hLow)
  have hLog := Real.log_le_log (Real.rpow_pos_of_pos hs _) hRatio
  rw [Real.log_rpow hs] at hLog
  have hArg : (-1/4:ℝ) ≤ logArgument δ a s (b^2) :=
    (le_div_iff₀ (Real.log_pos hs₁)).2 hLog
  change (newtonColourLogFactor δ a s (b^2))^2 = 0
  rw [logFactor_eq, ite_eq_right hb₂.ne', logTransition_right hArg, zero_pow (by decide)]

/-- Below the strength threshold the affine centre stays strictly inside
its plateau, uniformly over all comparable stages and raw cutoffs. -/
theorem broad_share_threshold {W : Windows} {c : Constants} {N : ℕ}
    (w : SplittingWindows N c) {δ K : ℝ} (hδ : 0 < δ) (hK : 1 ≤ K) :
    ∀ᶠ l : ℝ in atTop, ∀ (j i : ℕ), w.J i ≤ 2 * broadShareStage W l →
      ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (labelWeight 2) f) →
      ∀ {b : ℝ}, 0 < b → b ≤ (broadShareStage W l)^(-1/32:ℝ) →
      normAmp (weightAmp (labelWeight 2) f) ≤ K*b →
      (w.J i)^(1/64:ℝ)*newtonProfileCentre c l (r j)
        ((w.J i)^32 / idealColourCutRadius w i) f < δ^2/4 := by
  let D := (2:ℝ)^(1/64:ℝ)*c.length^2*K^2
  have hStage := broad_share_stage_top W
  have hPower : Tendsto (fun l => (broadShareStage W l)^(3/64:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/64)).comp hStage
  filter_upwards [hStage.eventually_ge_atTop 1, hPower.eventually_gt_atTop (D/(δ^2/4))]
    with l hl hLarge j i hJ f hf hf₂ b hb hB hSize
  let s := broadShareStage W l
  let q := newtonProfileCentre c l (r j) ((w.J i)^32 / idealColourCutRadius w i) f
  have hs : 0 < s := zero_lt_one.trans_le hl
  have hJ₀ : 0 ≤ w.J i := (by norm_num : (0:ℝ) ≤ 3).trans (w.stage i).1
  have hK₀ := zero_le_one.trans hK
  have hδ₂ : 0 < δ^2/4 := by positivity
  have hSize' : normAmp (weightAmp (labelWeight 2) f) ≤ K*s^(-1/32:ℝ) :=
    hSize.trans (mul_le_mul_of_nonneg_left hB hK₀)
  have hCentre := broad_profile_weighted_square c l (r j) ((w.J i)^32 / idealColourCutRadius w i)
    hf hf₂
  have hq : q ≤ c.length^2*(K*s^(-1/32:ℝ))^2 := hCentre.2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hSize' 2) (sq_nonneg _))
  change (w.J i)^(1/64:ℝ)*q < _
  calc
    _ ≤ (2*s)^(1/64:ℝ) * (c.length^2*(K*s^(-1/32:ℝ))^2) :=
      mul_le_mul (Real.rpow_le_rpow hJ₀ hJ (by norm_num)) hq hCentre.1
        (Real.rpow_nonneg (by positivity) _)
    _ = D * s^(-3/64:ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hs.le, mul_pow K,
        ← Real.rpow_mul_natCast hs.le, show (-1/32:ℝ)*(2:ℕ) = -1/16 by norm_num]
      calc
        _ = D * (s^(1/64:ℝ)*s^(-1/16:ℝ)) := by dsimp only [D]; ring
        _ = _ := by rw [← Real.rpow_add hs]; norm_num
    _ = D / s^(3/64:ℝ) := by
      rw [show (-3/64:ℝ) = -(3/64) by norm_num, Real.rpow_neg hs.le]
      exact (div_eq_mul_inv D _).symm
    _ < δ^2/4 := (div_lt_iff₀ (Real.rpow_pos_of_pos hs _)).2 (by
      simpa only [mul_comm (δ^2/4)] using (div_lt_iff₀ hδ₂).1 hLarge)

end QG.Scalar.Dynamics.Radiation
