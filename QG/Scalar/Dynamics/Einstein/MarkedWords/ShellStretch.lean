import QG.Scalar.Dynamics.Einstein.MarkedWords.CutWeights
import QG.Scalar.Fields.Returns.Sharp.SharpReturnSecondShift
import QG.Scalar.Geometry.Flow.Composition

/-! Logarithmic shell and comoving shift bounds for the probe removal weights. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Removal
open private shiftAmp_dilate' from QG.Scalar.Fields.Returns.Sharp.SharpReturnSecondShift
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private amplitude_congr norm_congr from QG.Scalar.Geometry.Flow.Composition

/-- Each fixed shell power uses at most one quarter of an inverse radius
and arbitrarily little of the large scale. -/
theorem shellStretch_power (n : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C > (0 : ℝ),
    ∀ {r L : ℝ}, 0 < r → 1 ≤ L →
      shellStretch r L ^ n ≤ C * L ^ ε * legLoss r := by
  let p := min (1/4 : ℝ) ε
  have hp : 0 < p := lt_min (by norm_num) hε
  have hp₁ : p ≤ 1/4 := min_le_left _ _
  have hp₂ : p ≤ ε := min_le_right _ _
  let a : ℝ := p / (n + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have haInv : 1 ≤ a⁻¹ := by
    refine one_le_inv_iff₀.mpr ⟨ha, ?_⟩
    dsimp [a]
    rw [div_le_iff₀ (by positivity), one_mul]
    linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have han : a * n ≤ p := by
    dsimp [a]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨(2 * a⁻¹)^n * (5 : ℝ)^p, by positivity, ?_⟩
  intro r L hr hL
  let x := 2 + (1 + 2 / r) * L
  let s := max 1 r⁻¹
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hs : 1 ≤ s := le_max_left _ _
  have hx : 1 ≤ x := by
    dsimp [x]
    have h : 0 ≤ (1 + 2 / r) * L := by positivity
    linarith
  have hx₀ := zero_lt_one.trans_le hx
  have hR : 1 ≤ x ^ a := Real.one_le_rpow hx ha.le
  have hB : 1 ≤ a⁻¹ * x^a := one_le_mul_of_one_le_of_one_le haInv hR
  have hLog : Real.log x ≤ a⁻¹ * x^a := by
    simpa only [div_eq_mul_inv, mul_comm] using Real.log_le_rpow_div hx₀.le ha
  have hRoot : Real.sqrt (Real.log x) ≤ a⁻¹ * x^a := by
    apply (Real.sqrt_le_left (zero_le_one.trans hB)).2
    exact hLog.trans (by nlinarith [mul_nonneg (zero_le_one.trans hB) (sub_nonneg.mpr hB)])
  have hShell : shellStretch r L ≤ (2 * a⁻¹) * x^a := by
    unfold shellStretch rareReturn_annularLog
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (max_le hB hRoot) (by norm_num)
  have hShell₀ : 0 ≤ shellStretch r L :=
    mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left _ _))
  have hxUpper : x ≤ 5 * L * s := by
    have hLS : L ≤ L * s := le_mul_of_one_le_right hL₀.le hs
    have hInv : r⁻¹ * L ≤ L * s := by
      rw [mul_comm L s]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hL₀.le
    dsimp only [x]
    rw [add_mul, one_mul, div_eq_mul_inv, mul_assoc]
    linarith
  have hsQuarter : s ^ (1/4 : ℝ) = legLoss r := by
    have hInvPow : r⁻¹ ^ (1/4 : ℝ) = r ^ (-1/4 : ℝ) := by
      rw [Real.inv_rpow hr.le, show (-1/4 : ℝ) = -(1/4) by ring, Real.rpow_neg hr.le]
    have hMon := fun {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) =>
      Real.rpow_le_rpow hu huv (by norm_num : 0 ≤ (1/4 : ℝ))
    unfold s legLoss
    by_cases h : r⁻¹ ≤ 1
    · rw [max_eq_left h, Real.one_rpow, max_eq_left]
      simpa only [hInvPow, Real.one_rpow] using hMon (inv_nonneg.mpr hr.le) h
    · have h' := le_of_not_ge h
      rw [max_eq_right h', hInvPow, max_eq_right]
      simpa only [Real.one_rpow, hInvPow] using hMon zero_le_one h'
  calc
    _ ≤ ((2 * a⁻¹) * x^a)^n := pow_le_pow_left₀ hShell₀ hShell n
    _ = (2 * a⁻¹)^n * x^(a*n) := by rw [mul_pow, Real.rpow_mul_natCast hx₀.le]
    _ ≤ (2 * a⁻¹)^n * x^p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx han) (by positivity)
    _ ≤ (2 * a⁻¹)^n * (5 * L * s)^p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx₀.le hxUpper hp.le) (by positivity)
    _ ≤ _ := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 5 * L) (zero_le_one.trans hs),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) hL₀.le, ← hsQuarter, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hp₂)
        (by positivity)) (Real.rpow_le_rpow_of_exponent_le hs hp₁)
        (Real.rpow_nonneg (zero_le_one.trans hs) _) (by positivity)

/-- Both quarter-power losses fit within the original half-power removal weight. -/
theorem legLoss_sq {r : ℝ} (hr : 0 < r) : legLoss r ^ 2 ≤ 1 + r ^ (-1/2 : ℝ) := by
  have hPow : (r ^ (-1/4 : ℝ)) ^ 2 = r ^ (-1/2 : ℝ) := by
    rw [← Real.rpow_mul_natCast hr.le]
    congr 1
    norm_num
  unfold legLoss
  rcases le_total (r ^ (-1/4 : ℝ)) 1 with h | h
  · rw [max_eq_left h, one_pow]
    exact le_add_of_nonneg_right (Real.rpow_nonneg hr.le _)
  · rw [max_eq_right h, hPow]
    exact le_add_of_nonneg_left zero_le_one

/-- Undoing the dilation on the white shift retains the original weighted
Lebesgue L² price at every polynomial order, with the norm-two shift factor. -/
theorem undilated_shift_weight {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (m : ℕ) (hw : Amplitude (weightAmp (probeRemovalWeight m) f)) :
    let u := dilate L⁻¹ (frameRep (shift (dilate L f)))
    Amplitude (weightAmp (probeRemovalWeight m) u) ∧
      normAmp (weightAmp (probeRemovalWeight m) u) ≤
        2 * normAmp (weightAmp (probeRemovalWeight m) f) := by
  dsimp only
  have he := dilate_congr_amp (inv_pos.mpr hL) (shift_rep (dilate_valid hL hf))
  rw [shiftAmp_dilate', show dilate L⁻¹ (dilate L (shiftAmp f)) = shiftAmp f by
    simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) (shiftAmp f)] at he
  have hW : weightAmp (probeRemovalWeight m) (dilate L⁻¹ (frameRep (shift (dilate L f))))
      =ᵐ[volume] weightAmp (probeRemovalWeight m) (frameRep (shift f)) :=
    (he.trans (shift_rep hf).symm).mono fun k hk => by simp only [weightAmp, hk]
  obtain ⟨hValid, hNorm⟩ := weighted_shift_bound (probeRemovalWeight m)
    (fun k => by simp [probeRemovalWeight, removalWeight]) hf hw
  exact ⟨amplitude_congr hW.symm hValid, (norm_congr hW).trans_le hNorm⟩

end QG.Scalar.Dynamics.Einstein
