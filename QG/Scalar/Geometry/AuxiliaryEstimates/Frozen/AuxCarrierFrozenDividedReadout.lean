import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierMassPrice
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderL1Readout

/-! A divided entrance price controls the ordinary Fourier L¹ norm of
the coefficient and its actual lifted gradient. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

theorem enorm_liftedCoefficientDerivative_le_dividedPrice
    (ε Q : ℝ) (m : ℕ) (i : Axis) (a da : CylinderL1)
    (hda : ⇑da =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i a) :
    ‖da‖ₑ ≤ carrierDividedCoefficientPrice ε Q m a := by
  let F (p : PhaseFrequency) := cylinderRescaledMode ε m (fun l k => a (l,k)) p
  let B (p : PhaseFrequency) := bracket (shiftedFrequency Q p.1 p.2)
  have h₁ : eLpNorm (⇑da : PhaseFrequency → ℂ) 1 phaseFrequencyMeasure ≤
      eLpNorm (fun p => (B p : ℂ) * F p) 1 phaseFrequencyMeasure := by
    apply eLpNorm_mono_ae (Lp.stronglyMeasurable da).aestronglyMeasurable
    filter_upwards [hda] with p hp
    let W : ℝ := (1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2)^m
    have hW : 1 ≤ W := one_le_pow₀ (by
      nlinarith only [sq_nonneg (p.1 : ℝ), mul_nonneg (sq_nonneg ε) (sq_nonneg ‖p.2‖)])
    have hB : 1 ≤ B p := QG.Geometry.one_le_bracket _
    have hMul : ‖auxModeMultiplier Q i p.1 p.2‖ ≤ B p :=
      (norm_auxModeMultiplier_le Q i p.1 p.2).trans (Real.le_sqrt_of_sq_le (by linarith))
    change ‖da p‖ ≤ ‖(B p : ℂ) * ((W : ℂ) * a p)‖
    rw [hp, cylinderDerivativeDensity, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hB),
      Real.norm_of_nonneg (zero_le_one.trans hW)]
    exact (mul_le_mul_of_nonneg_right hMul (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) hW) (zero_le_one.trans hB))
  rw [← Lp.enorm_def] at h₁
  refine h₁.trans ?_
  change _ ≤ ENNReal.ofReal (3 * (2 : ℝ)^m) * _
  conv_lhs => rw [← one_mul (eLpNorm (fun p => (B p : ℂ) * F p) 1 phaseFrequencyMeasure)]
  apply mul_le_mul' _ le_rfl
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have hm : 1 ≤ (2 : ℝ)^m := one_le_pow₀ (by norm_num)
  linarith

theorem norm_cylinderL1Readout_re_le_of_dividedPrice (ε Q : ℝ) (m : ℕ)
    (a : CylinderL1) (i : Axis) (da : CylinderL1)
    (hda : ⇑da =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i a)
    {F : ℝ} (hF : 0 ≤ F) (hPrice : carrierDividedCoefficientPrice ε Q m a ≤ ENNReal.ofReal F)
    (θ : ℝ) (x : Space3) :
    ‖(cylinderL1Readout 0 θ x a).re‖ ≤ ‖auxFourierNormalization‖ * F ∧
    ‖(cylinderL1Readout 0 θ x da).re‖ ≤ ‖auxFourierNormalization‖ * F := by
  have hNorm (b : CylinderL1) (hb : ‖b‖ₑ ≤ ENNReal.ofReal F) :
      ‖(cylinderL1Readout 0 θ x b).re‖ ≤ ‖auxFourierNormalization‖ * F := by
    have h₁ : ‖b‖ ≤ F := by
      simpa only [toReal_enorm, ENNReal.toReal_ofReal hF] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    exact (Complex.abs_re_le_norm _).trans ((cylinderL1Readout_norm_le 0 θ x b).trans
      (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)))
  exact ⟨hNorm a ((enorm_le_carrierDividedCoefficientPrice ε Q m a).trans hPrice),
    hNorm da ((enorm_liftedCoefficientDerivative_le_dividedPrice ε Q m i a da hda).trans hPrice)⟩

theorem norm_cylinderL1Readout_split_gradient_le (ε Q : ℝ) (m : ℕ)
    (a a₀ : CylinderL1) (i : Axis) (da da₀ dD : CylinderL1)
    (hda : ⇑da =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i a)
    (hda₀ : ⇑da₀ =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i a₀)
    (hdD : ⇑dD =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i (a-a₀))
    {F B : ℝ} (hF : 0 ≤ F) (hPrice : carrierDividedCoefficientPrice ε Q m a₀ ≤ ENNReal.ofReal F)
    (θ : ℝ) (x : Space3)
    (hValue : ‖(cylinderL1Readout 0 θ x a).re‖ ≤ B)
    (hGrad : ‖(cylinderL1Readout 0 θ x da).re‖ ≤ B) :
    ‖(cylinderL1Readout 0 θ x (a-a₀)).re‖ ≤ B + ‖auxFourierNormalization‖ * F ∧
    ‖(cylinderL1Readout 0 θ x dD).re‖ ≤ B + ‖auxFourierNormalization‖ * F := by
  have hD : dD = da-da₀ := by
    apply Lp.ext
    filter_upwards [hdD,hda,hda₀,Lp.coeFn_sub da da₀] with p hd h₁ h₂ h₃
    change dD p = _ at hd
    change da p = _ at h₁
    change da₀ p = _ at h₂
    change (da-da₀) p = _ at h₃
    rw [hd,h₃,Pi.sub_apply,h₁,h₂]
    simp only [cylinderDerivativeDensity,Pi.sub_apply,mul_sub]
  obtain ⟨h₀,hD₀⟩ := norm_cylinderL1Readout_re_le_of_dividedPrice ε Q m a₀ i da₀ hda₀ hF hPrice θ x
  rw [hD]
  simp only [map_sub, Complex.sub_re]
  exact ⟨(norm_sub_le _ _).trans (add_le_add hValue h₀), (norm_sub_le _ _).trans (add_le_add hGrad hD₀)⟩

end QG.Scalar.Geometry.AuxiliaryPrice
