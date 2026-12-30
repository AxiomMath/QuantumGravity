import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierTaylorDifferenceL2

/-! Mixed Fourier prices for fixed entrance multipliers and evolved
configuration increments. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm carrierRescaledNorm_const_mul eLpNorm_cylinderMode_L1_eq
  eLpNorm_cylinderMode_L2_le from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

theorem eLpNorm_cylinderRescaledMode_one_le_modeSourceNorm {ε : ℝ} (hε : |ε| ≤ 1) (m : ℕ)
    {f : ModeDensity} (hf : ∀ l, Measurable (f l)) :
    eLpNorm (cylinderRescaledMode ε m f) 1 phaseFrequencyMeasure ≤ modeSourceNorm (2*m) 1 f := by
  have hMeas (l : ℤ) : Measurable (weightedMode (2*m) f l) :=
    (Complex.continuous_ofReal.measurable.comp (continuous_auxModeWeight (2*m) l).measurable).mul
      (hf l)
  rw [← show modeSourceNorm 0 1 (weightedMode (2*m) f) = modeSourceNorm (2*m) 1 f from by
    unfold modeSourceNorm
    apply tsum_congr
    intro l
    congr 1
    funext k
    simp [weightedMode, auxModeWeight],
    ← eLpNorm_cylinderMode_L1_eq _ hMeas]
  apply eLpNorm_mono (cylinderRescaledMode_measurable ε m hf).aestronglyMeasurable
  intro p
  have hε₂ : ε^2 ≤ 1 := (sq_le_sq.mpr (by simpa using hε)).trans_eq (one_pow 2)
  have hP : 1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2 ≤
      (1 + (p.1 : ℝ)^2) * (1 + ‖p.2‖^2) := by
    nlinarith only [mul_le_mul_of_nonneg_right hε₂ (sq_nonneg ‖p.2‖),
      mul_nonneg (sq_nonneg (p.1 : ℝ)) (sq_nonneg ‖p.2‖)]
  rw [norm_weightedMode]
  have hWeight : auxModeWeight (2*m) p.1 p.2 =
      ((1 + (p.1 : ℝ)^2) * (1 + ‖p.2‖^2))^m := by
    change (Real.sqrt (1 + (p.1 : ℝ)^2) * Real.sqrt (1 + ‖p.2‖^2))^(2*m) = _
    rw [pow_mul, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [hWeight]
  simp only [cylinderRescaledMode, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ (1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2)^m by positivity)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hP m) (norm_nonneg _)

private theorem carrierRescaledNorm_convolution_eq {f g : ModeDensity}
    (ε : ℝ) (m : ℕ) (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l))
    (hf₁ : modeSourceNorm 0 1 f < ∞) (hg₂ : carrierRescaledNorm ε m g < ∞) :
    carrierRescaledNorm ε m (normalizedModeProduct f g) =
      ‖(auxFourierNormalization : ℂ)‖ₑ *
        carrierRescaledNorm ε m (fun l k => cylinderConvolutionRaw
          (fun p => f p.1 p.2) (fun p => g p.1 p.2) (l,k)) := by
  have he := cylinderConvolutionRaw_ae_modeProduct (measurable_from_prod_countable_right hf)
    (measurable_from_prod_countable_right hg)
    ((eLpNorm_cylinderMode_L1_eq f hf).trans_lt hf₁)
    ((eLpNorm_cylinderMode_L2_le ε m hg).trans_lt hg₂)
  unfold normalizedModeProduct
  rw [carrierRescaledNorm_const_mul]
  congr 1
  apply eLpNorm_congr_ae
  filter_upwards [he] with p hp
  change cylinderConvolutionRaw (fun q => f q.1 q.2) (fun q => g q.1 q.2) p = _ at hp
  obtain ⟨l,k⟩ := p
  simp only [cylinderRescaledMode, hp]

/-- The entrance multiplier uses weighted Fourier L¹ at order `2*m`.
Only the differentiated input is measured in rescaled weighted L². -/
theorem carrierRescaledNorm_frozen_product_le {ε : ℝ} (hε : |ε| ≤ 1) (m : ℕ)
    {f g : ModeDensity} (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l))
    (hf₁ : modeSourceNorm (2*m) 1 f < ∞) (hg₂ : carrierRescaledNorm ε m g < ∞) :
    carrierRescaledNorm ε m (normalizedModeProduct f g) ≤
      (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((2 : ℝ)^m)) *
        (modeSourceNorm (2*m) 1 f * carrierRescaledNorm ε m g) := by
  rw [carrierRescaledNorm_convolution_eq ε m hf hg
    ((modeSourceNorm_order_mono (Nat.zero_le _) 1 f).trans_lt hf₁) hg₂, mul_assoc]
  exact mul_le_mul' le_rfl ((eLpNorm_cylinderRescaledMode_convolutionRaw_le ε m
    (measurable_from_prod_countable_right hf) (measurable_from_prod_countable_right hg)).trans
    (mul_le_mul' le_rfl (mul_le_mul' (eLpNorm_cylinderRescaledMode_one_le_modeSourceNorm hε m hf) le_rfl)))

/-- The frozen multiplier may stand on either side of the convolution. -/
theorem carrierRescaledNorm_frozen_product_right_le {ε : ℝ} (hε : |ε| ≤ 1) (m : ℕ)
    {f g : ModeDensity} (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l))
    (hf₂ : carrierRescaledNorm ε m f < ∞)
    (hg₁ : modeSourceNorm (2*m) 1 g < ∞) :
    carrierRescaledNorm ε m (normalizedModeProduct f g) ≤
      (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((2 : ℝ)^m)) *
        (modeSourceNorm (2*m) 1 g * carrierRescaledNorm ε m f) := by
  have hF : Measurable (fun p : PhaseFrequency => f p.1 p.2) :=
    measurable_from_prod_countable_right hf
  have hG : Measurable (fun p : PhaseFrequency => g p.1 p.2) :=
    measurable_from_prod_countable_right hg
  have he := cylinderConvolutionRaw_exists_ae_right hF hG
    ((eLpNorm_cylinderMode_L2_le ε m hf).trans_lt hf₂)
    ((eLpNorm_cylinderMode_L1_eq g hg).trans_lt
      ((modeSourceNorm_order_mono (Nat.zero_le _) 1 g).trans_lt hg₁))
  have hc : cylinderConvolutionRaw (fun p => f p.1 p.2) (fun p => g p.1 p.2) =ᵐ[phaseFrequencyMeasure]
      fun p => modeProduct f g p.1 p.2 := by
    filter_upwards [he] with p hp
    let H (q : PhaseFrequency) := f q.1 q.2 * g (p.1-q.1) (p.2-q.2)
    change Integrable H ((Measure.count : Measure ℤ).prod (volume : Measure Space3)) at hp
    change (∫ q, H q ∂(Measure.count : Measure ℤ).prod volume) = _
    rw [integral_prod H hp, integral_countable hp.integral_prod_left]
    simp only [count_real_singleton, one_smul]
    rfl
  have hswap := cylinderConvolutionRaw_ae_modeProduct hG hF
    ((eLpNorm_cylinderMode_L1_eq g hg).trans_lt
      ((modeSourceNorm_order_mono (Nat.zero_le _) 1 g).trans_lt hg₁))
    ((eLpNorm_cylinderMode_L2_le ε m hf).trans_lt hf₂)
  have hEq : carrierRescaledNorm ε m (normalizedModeProduct f g) =
      carrierRescaledNorm ε m (normalizedModeProduct g f) := by
    apply eLpNorm_congr_ae
    filter_upwards [hc,hswap] with p hp hq
    have heq := hp.symm.trans ((congrFun (cylinderConvolutionRaw_comm _ _) p).trans hq)
    simp only [cylinderRescaledMode, normalizedModeProduct, heq]
  rw [hEq]
  exact carrierRescaledNorm_frozen_product_le hε m hg hf hg₁ hf₂

end QG.Scalar.Geometry.AuxiliaryPrice
