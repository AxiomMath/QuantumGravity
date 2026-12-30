import QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadStageLog
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadPrices

/-! Decay of the stage prices on the retained quadratic shells. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering
open QG.Canonical.RadialDelay (Windows)
open private affineLog_subpower from QG.Scalar.Fields.Returns.Gap.RareReturnGapSchedule

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {N : ℕ} {c : Constants}

private theorem broad_tangent_stage_decay (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, K * wickVertexDyadicStageLength u ^ 126 * (u^(1/32:ℝ))⁻¹ ≤ ε := by
  have hLog := affineLog_subpower (A := 2) (B := 1) (by norm_num) zero_le_one
    (1/8064) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hLog,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/64)).eventually_ge_atTop (|K|/ε)]
    with u hu hSmall hScale
  have hu₀ := zero_lt_one.trans_le hu
  have hLog₀ := Real.log_nonneg hu
  have hLen₀ : 0 ≤ wickVertexDyadicStageLength u := by
    unfold wickVertexDyadicStageLength
    exact add_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_right hLog₀))
  have hLen : wickVertexDyadicStageLength u ≤ u^(1/8064:ℝ) := by
    calc
      _ ≤ 2 + 1 * Real.log u := by
        unfold wickVertexDyadicStageLength
        linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log u by linarith only [hLog₀])]
      _ ≤ _ := (le_abs_self _).trans (by simpa only [id_eq, zero_add] using hSmall)
  have hPow : wickVertexDyadicStageLength u ^ 126 ≤ u^(1/64:ℝ) := calc
    _ ≤ (u^(1/8064:ℝ))^126 := pow_le_pow_left₀ hLen₀ hLen _
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hu₀.le]; norm_num
  have hK : |K| ≤ ε * u^(1/64:ℝ) := by
    simpa only [mul_comm ε] using (div_le_iff₀ hε).mp hScale
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hu₀ _)).mpr
  calc
    _ ≤ |K| * u^(1/64:ℝ) :=
      mul_le_mul (le_abs_self _) hPow (pow_nonneg hLen₀ _) (abs_nonneg _)
    _ ≤ (ε * u^(1/64:ℝ)) * u^(1/64:ℝ) :=
      mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hu₀.le _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hu₀]; norm_num

/-- The lower radius forces the shell stages to infinity, while the upper
radius and paid threshold bound their fixed powers at the incident scale. -/
theorem broad_tangent_stages {W : Windows} {j₀ : ℕ} {w : SplittingWindows N c}
    (h : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hPay : ∀ᶠ t in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage t) ≤ t)
    (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i, L n^(98/100:ℝ) ≤ idealColourCutRadius w i →
      idealColourCutRadius w i ≤ (L n)^32 →
      let u := w.J i
      let z := wickVertexDyadicStageLength u
      K*z^126*(u^(1/32:ℝ))⁻¹ ≤ ε ∧ K*z^122*(L n^(1/100:ℝ))⁻¹ ≤ ε := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp (broad_tangent_stage_decay K hε)
  have hLower : Tendsto (fun n => (W.stage (L n^(98/100:ℝ)) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (W.unbounded.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 98/100)).comp hL))
  have hLog : Tendsto (fun n => Real.log (L n)) atTop atTop := Real.tendsto_log_atTop.comp hL
  have hPrice := broad_subpower_price hLog (broad_stage_log W hL hPay) (|K| * (2:ℝ)^122) 122
  have hScale : Tendsto (fun n => L n^(1/200:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/200)).comp hL
  filter_upwards [hLower.eventually_ge_atTop U, hL.eventually_ge_atTop (1:ℝ),
    hPrice (1/200) (by norm_num), hScale.eventually_ge_atTop (1/ε)]
    with n hLow hl hSmall hLarge
  intro i hlo hhi u z
  have hStage : (W.stage (L n^(98/100:ℝ)) : ℝ) ≤ u := by
    change _ ≤ w.J i
    rw [h.index i, Nat.cast_le]
    exact W.increasing hlo
  refine ⟨hU u (hLow.trans hStage), ?_⟩
  have hl₀ := zero_lt_one.trans_le hl
  have hz₀ : 0 ≤ z := zero_le_one.trans (idealColourCut_stage w i).1
  have hUpper := (broad_stage_dominate h i hhi).2
  have hCoeff : 1 ≤ ε * L n^(1/200:ℝ) := by
    simpa only [mul_comm ε] using (div_le_iff₀ hε).mp hLarge
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hl₀ _)).mpr
  calc
    K*z^122 ≤ |K| * (2 * (W.stage (L n^32) : ℝ))^122 :=
      mul_le_mul (le_abs_self _) (pow_le_pow_left₀ hz₀ hUpper _) (pow_nonneg hz₀ _) (abs_nonneg _)
    _ = (|K| * (2:ℝ)^122) * (W.stage (L n^32) : ℝ)^122 := by rw [mul_pow, mul_assoc]
    _ ≤ (Real.log (L n))^(1/200:ℝ) :=
      (le_abs_self _).trans (by simpa only [zero_add] using hSmall)
    _ ≤ L n^(1/200:ℝ) :=
      Real.rpow_le_rpow (Real.log_nonneg hl) (Real.log_le_self hl₀.le) (by norm_num)
    _ ≤ (ε * L n^(1/200:ℝ)) * L n^(1/200:ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg hl₀.le _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hl₀]; norm_num

end QG.Scalar.Dynamics.Radiation
