import QG.Scalar.Fields.Newton.Activation.NewtonSoftReadings
import QG.Scalar.Fields.Newton.Angular.NewtonTaperLimit

/-! Pointwise limits for the three scalar masks on the high share. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Canonical.CellRegion
open private softAverageWeight from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier
open private trialLength_pos from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor
open private bandPower_tendsto_atTop from QG.Scalar.Fields.Newton.Angular.NewtonTaperLimit

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem share_stage_log_ratio {n : ℕ → ℝ} {j : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hj : ∀ᶠ m in atTop, n m ≤ (j m : ℝ) ∧ (j m : ℝ) ≤ 2 * n m) :
    Tendsto (fun m => Real.log (j m : ℝ) / Real.log (n m)) atTop (𝓝 1) := by
  have hInv : Tendsto (fun m => (Real.log (n m))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hn)
  have hUpper := (tendsto_const_nhds (x := (1 : ℝ))).add (hInv.const_mul (Real.log 2))
  rw [mul_zero, add_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
  · filter_upwards [hj, hn.eventually_gt_atTop 1] with m hm hn₁
    have hn₀ := zero_lt_one.trans hn₁
    exact (le_div_iff₀ (Real.log_pos hn₁)).mpr
      (by simpa only [one_mul] using Real.log_le_log hn₀ hm.1)
  · filter_upwards [hj, hn.eventually_gt_atTop 1] with m hm hn₁
    have hn₀ := zero_lt_one.trans hn₁
    have hLog := (Real.log_le_log (hn₀.trans_le hm.1) hm.2).trans_eq
      (Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn₀.ne')
    have hl := Real.log_pos hn₁
    calc
      _ ≤ (Real.log 2 + Real.log (n m)) / Real.log (n m) :=
        div_le_div_of_nonneg_right hLog hl.le
      _ = _ := by rw [add_div, div_self hl.ne', div_eq_mul_inv, add_comm]

private theorem share_theta_plateau (F : Profiles) {j : ℕ → ℕ} {s : ℕ → ℝ} {d K : ℝ}
    (hd : 0 < d) (hj : Tendsto (fun m => (j m : ℝ)) atTop atTop)
    (hs : ∀ᶠ m in atTop, 1 ≤ s m ∧ s m ≤ K * (j m : ℝ)^2) :
    ∀ᶠ m in atTop, theta F (j m) ((s m)⁻¹ * d) = 1 := by
  have hSquare : Tendsto (fun m => (j m : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hj
  have hBand : Tendsto (fun m => 8 * (j m : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : 0 < (3 / 4 : ℝ))).comp hj).const_mul_atTop (by norm_num)
  filter_upwards [hs, hSquare.eventually_ge_atTop (2 * K / d),
    hBand.eventually_ge_atTop (Real.log d)] with m hsm hLower hUpper
  have hs₀ := zero_lt_one.trans_le hsm.1
  let ω := (s m)⁻¹ * d
  have hω : 0 < ω := mul_pos (inv_pos.mpr hs₀) hd
  have hwUpper : ω ≤ d := mul_le_of_le_one_left hd.le (inv_le_one_of_one_le₀ hsm.1)
  have hStep : 2 ≤ ω * Real.exp ((j m : ℝ)^4) := by
    have hPrice : 2 * K ≤ d * (j m : ℝ)^2 := by
      simpa only [mul_comm d] using (div_le_iff₀ hd).mp hLower
    have hExp : (j m : ℝ)^4 ≤ Real.exp ((j m : ℝ)^4) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    calc
      _ ≤ (d * Real.exp ((j m : ℝ)^4)) / s m := by
        apply (le_div_iff₀ hs₀).mpr
        calc
          _ ≤ 2 * (K * (j m : ℝ)^2) := mul_le_mul_of_nonneg_left hsm.2 (by norm_num)
          _ = (2 * K) * (j m : ℝ)^2 := by ring
          _ ≤ (d * (j m : ℝ)^2) * (j m : ℝ)^2 :=
            mul_le_mul_of_nonneg_right hPrice (sq_nonneg _)
          _ = d * (j m : ℝ)^4 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hExp hd.le
      _ = _ := by dsimp only [ω]; rw [div_eq_mul_inv]; ring
  have hTurn : (Real.log ω - 8 * (j m : ℝ) ^ (3 / 4 : ℝ)) /
      (8 * (j m : ℝ) ^ (3 / 4 : ℝ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((Real.log_le_log hω hwUpper).trans hUpper)) (by positivity)
  change theta F (j m) ω = 1
  rw [theta, ite_eq_right (not_le.mpr hω), bandScale, Real.log_exp, F.stepUpper _ hStep]
  dsimp only
  rw [F.turnLower _ hTurn, Real.cos_zero, one_mul]

/-- At each nonzero momentum the rescaled scalar mask tends to one and the
angular mask reads the limiting logarithmic share. Above the lower share
threshold the lambda mask is eventually on its unit plateau. -/
theorem high_share_mask_weight (c : Constants) (F : Profiles)
    {n ρ s : ℕ → ℝ} {j : ℕ → ℕ} {u σ K : ℝ} (hσ : 0 < σ)
    (hn : Tendsto n atTop atTop)
    (hj : ∀ᶠ m in atTop, n m ≤ (j m : ℝ) ∧ (j m : ℝ) ≤ 2 * n m)
    (hs : ∀ᶠ m in atTop, 1 ≤ s m ∧ s m ≤ K * (j m : ℝ)^2)
    (hρ : ∀ᶠ m in atTop, ρ m ≠ 0)
    (hu : Tendsto (fun m => Real.log ((ρ m)^2) / Real.log (n m)) atTop (𝓝 u))
    (hScale : Tendsto (fun m => s m * (ρ m)^2) atTop (𝓝 σ))
    {k : Space3} (hk : k ≠ 0) :
    let ω m := (s m)⁻¹ * (c.length * ‖k‖)
    Tendsto (fun m => newtonSoftWeights F (j m) (ω m) k 1) atTop (𝓝 1) ∧
      Tendsto (fun m => newtonSoftWeights F (j m) (ω m) k 2)
        atTop (𝓝 (Real.smoothTransition (4 * u + 2))) ∧
      (-1 / 2 < u → Tendsto (fun m => newtonSoftWeights F (j m) (ω m) k 0) atTop (𝓝 1)) := by
  intro ω
  let d := c.length * ‖k‖
  have hd : 0 < d := mul_pos (trialLength_pos (c := c)) (norm_pos_iff.mpr hk)
  have hjR : Tendsto (fun m => (j m : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop (hj.mono fun _ hm => hm.1) hn
  have hω₀ : ∀ᶠ m in atTop, 0 < ω m :=
    hs.mono fun _ hm => mul_pos (inv_pos.mpr (zero_lt_one.trans_le hm.1)) hd
  have hωD : ∀ᶠ m in atTop, ω m ≤ d :=
    hs.mono fun _ hm => mul_le_of_le_one_left hd.le (inv_le_one_of_one_le₀ hm.1)
  have hTheta : ∀ᶠ m in atTop, theta F (j m) (ω m) = 1 :=
    share_theta_plateau F hd hjR hs
  have hStage : Tendsto (fun m => Real.log ((ρ m)^2) / Real.log (j m : ℝ)) atTop (𝓝 u) := by
    have h := hu.div (share_stage_log_ratio hn hj) one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 1, hjR.eventually_gt_atTop 1] with m hn₁ hj₁
    change (Real.log ((ρ m)^2) / Real.log (n m)) /
      (Real.log (j m : ℝ) / Real.log (n m)) = Real.log ((ρ m)^2) / Real.log (j m : ℝ)
    field_simp [(Real.log_pos hn₁).ne', (Real.log_pos hj₁).ne']
  let v (m : ℕ) := d / (s m * (ρ m)^2)
  have hV : Tendsto v atTop (𝓝 (d / σ)) := tendsto_const_nhds.div hScale hσ.ne'
  have hLogV : Tendsto (fun m => Real.log (v m)) atTop (𝓝 (Real.log (d / σ))) :=
    (Real.continuousAt_log (div_pos hd hσ).ne').tendsto.comp hV
  have hInv : Tendsto (fun m => (Real.log (j m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hjR)
  have hFreq : Tendsto (fun m => Real.log (ω m) / Real.log (j m : ℝ)) atTop (𝓝 u) := by
    have h := hStage.add (hLogV.mul hInv)
    rw [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [hs, hρ] with m hsm hρm
    have hs₀ := zero_lt_one.trans_le hsm.1
    have hρ₂ := pow_ne_zero 2 hρm
    have he : ω m = (ρ m)^2 * v m := by
      change (s m)⁻¹ * d = _
      dsimp only [v]
      field_simp [hs₀.ne', hρ₂]
    have hv₀ : v m ≠ 0 := div_ne_zero hd.ne' (mul_ne_zero hs₀.ne' hρ₂)
    simp only [he, Real.log_mul hρ₂ hv₀, div_eq_mul_inv, add_mul]
  have hAngular : Tendsto (fun m => softAverageWeight (j m) (ω m))
      atTop (𝓝 (Real.smoothTransition (4 * u + 2))) := by
    refine ((Real.smoothTransition.continuous.tendsto _).comp
      ((hFreq.const_mul 4).add_const 2)).congr' ?_
    filter_upwards [hω₀] with m hm
    rw [Function.comp_apply, softAverageWeight, ite_eq_right (not_le.mpr hm)]
  refine ⟨?_, ?_, ?_⟩
  · change Tendsto (fun m => theta F (j m) (ω m)^2) atTop (𝓝 1)
    exact tendsto_const_nhds.congr' (hTheta.mono fun _ hm => by simp only [hm, one_pow])
  · change Tendsto (fun m => theta F (j m) (ω m)^2 * softAverageWeight (j m) (ω m))
      atTop (𝓝 (Real.smoothTransition (4 * u + 2)))
    exact hAngular.congr' (hTheta.mono fun _ hm => by simp only [hm, one_pow, one_mul])
  · intro hu₀
    have hThreshold : -(1 : ℝ) < u := by linarith only [hu₀]
    change Tendsto (fun m => F.lambda (j m) (ω m)^2) atTop (𝓝 1)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hFreq.eventually (eventually_gt_nhds hThreshold), hω₀, hωD,
      hjR.eventually_ge_atTop (3 : ℝ), hjR.eventually_ge_atTop (2 * d)]
      with m hRate hPos hTop hj₃ hLarge
    have hj₁ : 1 < (j m : ℝ) := (by norm_num : (1 : ℝ) < 3).trans_le hj₃
    have hLower : (j m : ℝ)⁻¹ ≤ ω m := by
      apply (Real.log_le_log_iff (inv_pos.mpr (zero_lt_one.trans hj₁)) hPos).mp
      rw [Real.log_inv]
      have h := (lt_div_iff₀ (Real.log_pos hj₁)).mp hRate
      linarith only [h]
    have hUpper : ω m ≤ (j m : ℝ) / 2 := hTop.trans
      ((le_div_iff₀ (by norm_num : 0 < (2 : ℝ))).mpr (by simpa only [mul_comm d] using hLarge))
    rw [F.lambdaCore (j m) (by exact_mod_cast hj₃) _ ⟨hLower, hUpper⟩, one_pow]

end QG.Scalar.Fields
