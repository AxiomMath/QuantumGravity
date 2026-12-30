import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderEnvelopeLeibniz

/-! A physical derivative uses one ordinary envelope derivative. The
carrier price is confined to the longitudinal axis. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem auxModeMultiplier_envelope_le (Q : ℝ) (i : Axis) (p : PhaseFrequency) :
    ‖auxModeMultiplier Q i p.1 p.2‖ ≤
      (1 + |Q| * kr i 2) * Real.sqrt (1 + (p.1 : ℝ) ^ 2 + ‖p.2‖ ^ 2) := by
  have hsplit : auxModeMultiplier Q i p.1 p.2 =
      cylinderEnvelopeSymbol i.succ p + ((Q * kr i 2 : ℝ) : ℂ) * cylinderEnvelopeSymbol 0 p := by
    simp only [cylinderEnvelopeSymbol, Fin.cases_succ, Fin.cases_zero, auxModeMultiplier,
      zero_mul, add_zero]
    push_cast
    ring
  have hkr : 0 ≤ kr i 2 := by
    unfold kr
    split <;> norm_num
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hkr, add_mul, one_mul]
  exact add_le_add (norm_cylinderEnvelopeSymbol_le i.succ p)
    (mul_le_mul_of_nonneg_left (norm_cylinderEnvelopeSymbol_le 0 p)
      (mul_nonneg (abs_nonneg _) hkr))

/-- The support of the rate is unrestricted. At order (2s) the physical
derivative and at most (2s - 1) ordinary derivatives satisfy the same
cylindrical Sobolev price, with the carrier factor explicit. -/
theorem eLpNorm_cylinderEnvelopeJet_derivative_le {m s : ℕ} (I : Fin m → Index)
    (S : Finset (Fin m)) (hS : S.card + 1 ≤ 2 * s) (Q : ℝ) (i : Axis)
    {f : PhaseFrequency → ℂ} (hf : Measurable f) (p : ℝ≥0∞) :
    eLpNorm (cylinderEnvelopeJet I S (cylinderDerivativeDensity Q i f)) p phaseFrequencyMeasure ≤
      ENNReal.ofReal (1 + |Q| * kr i 2) *
        eLpNorm (cylinderWeightedMode s (fun l k => f (l, k))) p phaseFrequencyMeasure := by
  let C := 1 + |Q| * kr i 2
  have hkr : 0 ≤ kr i 2 := by
    unfold kr
    split <;> norm_num
  have hC : 0 ≤ C := by dsimp [C]; positivity
  rw [show ENNReal.ofReal C = ‖C‖ₑ by rw [← ofReal_norm, Real.norm_of_nonneg hC],
    ← eLpNorm_const_smul C]
  apply eLpNorm_mono_ae
    (cylinderEnvelopeJet_measurable I S (cylinderDerivativeDensity_measurable Q i hf)).aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  let B := 1 + (x.1 : ℝ) ^ 2 + ‖x.2‖ ^ 2
  let R := Real.sqrt B
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hR : 0 ≤ R := Real.sqrt_nonneg B
  have hR₁ : 1 ≤ R := Real.le_sqrt_of_sq_le (by dsimp [B]; nlinarith [sq_nonneg (x.1 : ℝ), sq_nonneg ‖x.2‖])
  have hpow : R ^ (2 * s) = B ^ s := by rw [pow_mul]; dsimp [R]; rw [Real.sq_sqrt hB]
  have hj : ‖∏ j ∈ S, cylinderEnvelopeSymbol (I j) x‖ ≤ R ^ S.card := by
    rw [norm_prod]
    simpa only [Finset.prod_const] using
      (Finset.prod_le_prod₀ (s := S) (fun j _ => norm_nonneg (cylinderEnvelopeSymbol (I j) x))
        (fun j _ => norm_cylinderEnvelopeSymbol_le (I j) x))
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC]
  change ‖(∏ j ∈ S, cylinderEnvelopeSymbol (I j) x) * (auxModeMultiplier Q i x.1 x.2 * f x)‖ ≤
    C * ‖((B ^ s : ℝ) : ℂ) * f x‖
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hB _)]
  calc
    _ ≤ R ^ S.card * (C * R * ‖f x‖) :=
      mul_le_mul hj (mul_le_mul_of_nonneg_right (auxModeMultiplier_envelope_le Q i x) (norm_nonneg _)) (by positivity) (by positivity)
    _ = C * (R ^ (S.card + 1) * ‖f x‖) := by rw [pow_succ]; ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hR₁ hS).trans_eq hpow) (norm_nonneg _)) hC

end QG.Scalar.Geometry.AuxiliaryPrice
