import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierDividedConvolutionBound

/-! A fixed-scale reserve makes the low divided norm of the discarded tail
small without imposing a higher cap on the reached orbit. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem measurable_cylinderDensity (f : CylinderL2) (l : ℤ) :
    Measurable (fun k => f (l,k)) :=
  (Lp.stronglyMeasurable f).measurable.comp (measurable_const.prodMk measurable_id)

/-- The shifted divided norm is monotone in the ordinary rescaled order. -/
theorem carrierDividedRescaledNorm_order_mono (ε Q : ℝ) {r m : ℕ} (hrm : r ≤ m)
    (f : CylinderL2) : carrierDividedRescaledNorm ε Q r f ≤ carrierDividedRescaledNorm ε Q m f := by
  unfold carrierDividedRescaledNorm
  apply eLpNorm_mono (cylinderRescaledMode_measurable ε r (carrierDividedMode_measurable Q
    (measurable_cylinderDensity f))).aestronglyMeasurable
  intro p
  let X := 1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2
  have hX : 1 ≤ X := by dsimp [X]; nlinarith [sq_nonneg (p.1 : ℝ), mul_nonneg (sq_nonneg ε) (sq_nonneg ‖p.2‖)]
  simp only [cylinderRescaledMode, norm_mul, Complex.norm_real]
  change ‖X^r‖ * _ ≤ ‖X^m‖ * _
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ X^r), Real.norm_of_nonneg (by positivity : 0 ≤ X^m)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX hrm) (norm_nonneg _)

/-- The discarded part contracts in the top divided norm. In every lower
order its price has an extra inverse cutoff power. The carrier frequency
is unrestricted, including shifted-frequency cancellation. -/
theorem carrierDividedRescaledNorm_sub_cut_le_reserve {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (Q : ℝ) (r h n : ℕ) (f : CylinderL2) :
    carrierDividedRescaledNorm ε Q r (f - cylinderCut n f) ≤
      ENNReal.ofReal (((ε ^ 2 * (1 + (n : ℝ) ^ 2)) ^ h)⁻¹) * carrierDividedRescaledNorm ε Q (r + h) f := by
  let B := ((ε ^ 2 * (1 + (n : ℝ) ^ 2)) ^ h)⁻¹
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let W := cylinderRescaledMode ε (r + h) (carrierDividedMode Q (fun l k => f (l,k)))
  unfold carrierDividedRescaledNorm
  change _ ≤ ENNReal.ofReal B * eLpNorm W 2 phaseFrequencyMeasure
  rw [← show ‖B‖ₑ = ENNReal.ofReal B by rw [← ofReal_norm, Real.norm_of_nonneg hB], ← eLpNorm_const_smul]
  let v := f - cylinderCut n f
  refine eLpNorm_mono_ae (cylinderRescaledMode_measurable ε r
    (carrierDividedMode_measurable Q (measurable_cylinderDensity v))).aestronglyMeasurable ?_
  filter_upwards [Lp.coeFn_sub f (cylinderCut n f), cylinderCut_ae n f] with p hv hp
  change v p = _ at hv
  rw [Pi.sub_apply, hp] at hv
  let X := 1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2
  have hX : 0 ≤ X := by dsimp [X]; positivity
  let A := ((bracket (shiftedFrequency Q p.1 p.2) : ℂ))⁻¹
  change ‖(↑(X^r) : ℂ) * (A * v p)‖ ≤ ‖B • ((↑(X^(r+h)) : ℂ) * (A * f p))‖
  by_cases hn : p ∈ cylinderCutSet n
  · rw [indicator_of_mem hn, sub_self] at hv
    simpa only [hv, mul_zero, norm_zero] using norm_nonneg (B • ((↑(X^(r+h)) : ℂ) * (A * f p)))
  · rw [indicator_of_notMem hn, sub_zero] at hv
    have hfreq : ε^2 * (1 + (n : ℝ)^2) ≤ X := by
      have hε₂ : ε^2 ≤ 1 := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
      by_cases hl : |(p.1 : ℝ)| ≤ n
      · have hk : (n : ℝ) < ‖p.2‖ := lt_of_not_ge fun hh => hn
          ⟨hl, by simpa only [mem_closedBall, dist_zero_right] using hh⟩
        have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hk.le 2)
          (sq_nonneg ε)
        dsimp [X]
        nlinarith [sq_nonneg (p.1 : ℝ)]
      · have hm := pow_le_pow_left₀ (Nat.cast_nonneg n) (lt_of_not_ge hl).le 2
        rw [sq_abs] at hm
        have hs : ε^2 * (n : ℝ)^2 ≤ (n : ℝ)^2 := mul_le_of_le_one_left (sq_nonneg _) hε₂
        dsimp [X]
        nlinarith [mul_nonneg (sq_nonneg ε) (sq_nonneg ‖p.2‖)]
    have hXX : (ε^2 * (1 + (n : ℝ)^2))^h ≤ X^h := pow_le_pow_left₀ (by positivity) hfreq h
    have hBX : 1 ≤ B * X^h := (le_inv_mul_iff₀ (by positivity)).mpr (by simpa using hXX)
    simp only [hv, norm_smul, Real.norm_of_nonneg hB, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg hX _), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [pow_add, show B * (X^r * X^h) = X^r * (B * X^h) by ring]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (pow_nonneg hX _) hBX) (norm_nonneg _)

end QG.Scalar.Geometry.AuxiliaryPrice
