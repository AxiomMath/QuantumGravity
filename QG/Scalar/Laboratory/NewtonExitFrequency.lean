import QG.Scalar.Fields.Operators.Centres
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
import QG.Scalar.Geometry.Dirichlet.Agreement
import QG.Scalar.Geometry.Normalization.WeakSlope
import QG.Scalar.Integration.Calibration.CutWeylDriftBudget

/-! A uniform physical-frequency comparison of the true and fitted exit centres. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields
open QG.Scalar.Geometry (x_add x_smul xNorm_smul xNorm_add_le xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (x_sub)
open private correction_inner from QG.Scalar.Fields.Operators.Centres
open private toAmp_add from QG.Scalar.Fields.Operators.Restart
open private dilate_add_amp dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private normAmp_congr from QG.Scalar.Geometry.Spacetime.Restart
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option maxHeartbeats 800000 in
/-- An exit discrepancy of at most `ε²` in `X 6` increases the physical
frequency norm of the sheared centre by at most `K * ε`, uniformly in the dilation. -/
theorem newton_exit_frequency {c : Constants} (A : Shear c) {r : ℝ} (hr : 0 ≤ r) :
    ∃ K ≥ (0 : ℝ), ∀ {y Y : Amp}, X 6 y → X 6 Y →
      Amplitude (toAmp c y) → Amplitude (toAmp c Y) → xNorm 6 y ≤ r →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → xNorm 6 (Y - y) ≤ ε^2 → ∀ {L : ℝ}, 0 < L →
      normAmp (weightedAmp (centre A (L • dilate L (toAmp c Y))) (ScalarModel.BH.frequency c)) ≤
        normAmp (weightedAmp (centre A (L • dilate L (toAmp c y))) (ScalarModel.BH.frequency c)) + K * ε := by
  obtain ⟨D, hD, hDiagonal⟩ := shear_frequency_bound A
  obtain ⟨_, _, hBase⟩ := weakBound A r
  let B := c.length / Real.sqrt c.hbar
  let C := (3 / c.hbar) * (D * ((r + 1)^2 + r^2 + 2))
  have hB : 0 ≤ B := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hCoeff : 0 ≤ 3 / c.hbar := div_nonneg (by norm_num) c.quantum.le
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨B + c.length * C, add_nonneg hB (mul_nonneg (Real.sqrt_nonneg _) hC), ?_⟩
  intro y Y hy hY hAy hAY hyR ε hε hε₁ hClose L hL
  have hε₂ : ε^2 ≤ ε := by simpa only [pow_two] using mul_le_of_le_one_right hε.le hε₁
  let δ := Y - y
  let η := ε⁻¹ • δ
  have hδ : X 6 δ := x_sub hY hy
  have hη : X 6 η := x_smul _ hδ
  have hAδ : Amplitude (toAmp c δ) := by
    have he : toAmp c δ = toAmp c Y - toAmp c y := by
      funext k
      exact smul_sub _ _ _
    rw [he]
    exact amplitude_sub hAY hAy
  have hToAmpSmul (t : ℝ) (f : Amp) : toAmp c (t • f) = t • toAmp c f := by
    funext k
    exact smul_comm (Real.sqrt (c.hbar * ‖k‖))⁻¹ t (f k)
  have hAη : Amplitude (toAmp c η) := by
    dsimp only [η]
    rw [hToAmpSmul]
    exact line_valid hAδ _
  have hη₁ : xNorm 6 η ≤ 1 := by
    dsimp only [η]
    rw [xNorm_smul _ hδ, abs_of_pos (inv_pos.mpr hε)]
    calc
      _ ≤ ε⁻¹ * ε^2 := mul_le_mul_of_nonneg_left hClose (inv_nonneg.mpr hε.le)
      _ = ε := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
      _ ≤ 1 := hε₁
  have hSumNorm : xNorm 6 (y + η) ≤ r + 1 :=
    (xNorm_add_le hy hη).trans (add_le_add hyR hη₁)
  let P (f : Amp) := L • dilate L (toAmp c f)
  have hPAdd (f g : Amp) : P (f + g) = P f + P g := by
    simp only [P, toAmp_add, dilate_add_amp, smul_add]
  have hPSmul (t : ℝ) (f : Amp) : P (t • f) = t • P f := by
    have hDil : dilate L (t • toAmp c f) = t • dilate L (toAmp c f) := dilate_smul_amp L t _
    dsimp only [P]
    rw [hToAmpSmul, hDil, smul_comm L t]
  have hPValid {f : Amp} (hf : Amplitude (toAmp c f)) : Amplitude (P f) :=
    line_valid (dilate_valid hL hf) L
  have hδeq : δ = ε • η := by
    dsimp only [η]
    rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
  have hPdiff : P Y = P y + P δ := by
    have he : Y = y + δ := by dsimp only [δ]; abel
    exact (congrArg P he).trans (hPAdd y δ)
  let u := shift (P y)
  let v := shift (P η)
  have hShiftSum : shift (P (y + η)) = u + v := by
    rw [hPAdd, shift_add (hPValid hAy) (hPValid hAη)]
  have hShiftExit : shift (P Y) = u + ε • v := by
    rw [hPdiff, shift_add (hPValid hAy) (hPValid hAδ), hδeq, hPSmul]
    exact congrArg (u + ·) (shift_smul ε (hPValid hAη))
  have hAAdd : Amplitude (toAmp c (y + η)) := by
    rw [toAmp_add]
    exact amplitude_add hAy hAη
  let w := correction A (P Y) - correction A (P y)
  have hDual (n : ℕ) (test : realFrameSpace) :
      |⟪w, clipFrame n test⟫_ℝ| ≤ (C * ε) * ‖test‖ := by
    let q (x : realFrameSpace) := A.A x x (clipFrame n test)
    have hOne : |q (u + v)| ≤ D * (r + 1)^2 * ‖test‖ := by
      have h := hDiagonal (x_add hy hη) hAAdd hL n test
      rw [hShiftSum] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (xNorm_nonneg _ _) hSumNorm 2) hD)
        (norm_nonneg _))
    have hTwo : |q u| ≤ D * r^2 * ‖test‖ :=
      (hDiagonal hy hAy hL n test).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (xNorm_nonneg _ _) hyR 2) hD)
        (norm_nonneg _))
    have hThree : |q v| ≤ D * ‖test‖ := by
      have h := (hDiagonal hη hAη hL n test).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (xNorm_nonneg _ _) hη₁ 2) hD)
        (norm_nonneg _))
      simpa only [one_pow, mul_one] using h
    have hPolar : q (u + ε • v) - q u = ε * (q (u + v) - q u - q v) + ε^2 * q v := by
      simp only [q, map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
      ring
    have hBounds : |q (u + ε • v) - q u| ≤ D * ((r + 1)^2 + r^2 + 2) * ε * ‖test‖ := calc
      _ = |ε * (q (u + v) - q u - q v) + ε^2 * q v| := congrArg abs hPolar
      _ ≤ |ε * (q (u + v) - q u - q v)| + |ε^2 * q v| := abs_add_le _ _
      _ = ε * |q (u + v) - q u - q v| + ε^2 * |q v| := by
        rw [abs_mul, abs_mul (ε^2) (q v), abs_of_pos hε, abs_of_nonneg (sq_nonneg ε)]
      _ ≤ ε * (|q (u + v)| + |q u| + |q v|) + ε^2 * |q v| :=
        add_le_add (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
          (add_le_add_left (abs_sub _ _) _)) hε.le) le_rfl
      _ ≤ ε * (D * (r + 1)^2 * ‖test‖ + D * r^2 * ‖test‖ + D * ‖test‖) + ε * (D * ‖test‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hOne hTwo) hThree) hε.le)
          (mul_le_mul hε₂ hThree (abs_nonneg _) hε.le)
      _ = _ := by ring
    dsimp only [w]
    rw [inner_sub_left, correction_inner, correction_inner, hShiftExit,
      ← mul_sub, abs_mul, abs_of_nonneg hCoeff]
    change (3 / c.hbar) * |q (u + ε • v) - q u| ≤ _
    exact (mul_le_mul_of_nonneg_left hBounds hCoeff).trans_eq (by
      dsimp only [C]; ring)
  obtain ⟨hCorr, hCorrNorm⟩ := frequency_of_dual c w (mul_nonneg hC hε.le) hDual
  obtain ⟨hLinear, hLinearNorm⟩ := scaled_frequency c hδ hL
  have hCentre := (hBase hy hAy hyR hL).1
  have hConfig : configuration (correction A (P Y)) =ᵐ[volume]
      configuration (correction A (P y)) + configuration w := by
    have h := config_add (correction A (P y)) w
    have he : correction A (P y) + w = correction A (P Y) := by dsimp only [w]; abel
    rwa [he] at h
  let ω := ScalarModel.BH.frequency c
  have hSplit : weightedAmp (centre A (P Y)) ω =ᵐ[volume] weightedAmp (centre A (P y)) ω +
      (weightedAmp (P δ) ω + weightedAmp (configuration w) ω) := by
    filter_upwards [hConfig] with k hk
    change ω k • (P Y k + configuration (correction A (P Y)) k) =
      ω k • (P y k + configuration (correction A (P y)) k) +
        (ω k • P δ k + ω k • configuration w k)
    rw [hk, show P Y k = P y k + P δ k from congrFun hPdiff k]
    simp only [Pi.add_apply, smul_add]
    abel
  change normAmp (weightedAmp (centre A (P Y)) ω) ≤
    normAmp (weightedAmp (centre A (P y)) ω) + (B + c.length * C) * ε
  rw [normAmp_congr hSplit]
  apply (normAmp_add_bound hCentre (amplitude_add hLinear hCorr)).trans
  apply add_le_add_right
  calc
    normAmp (weightedAmp (P δ) ω + weightedAmp (configuration w) ω) ≤
        normAmp (weightedAmp (P δ) ω) + normAmp (weightedAmp (configuration w) ω) :=
      normAmp_add_bound hLinear hCorr
    _ ≤ B * ε + c.length * (C * ε) := add_le_add
      (hLinearNorm.trans (mul_le_mul_of_nonneg_left (hClose.trans hε₂) hB)) hCorrNorm
    _ = _ := by ring

end QG.Scalar.Laboratory
