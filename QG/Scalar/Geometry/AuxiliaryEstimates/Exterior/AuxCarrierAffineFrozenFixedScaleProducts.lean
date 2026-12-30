import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineFrozenOneSidedConvolution
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenTaylorDifference

/-! Weighted Fourier L¹ products for the frozen profile, on counting times
spatial Lebesgue measure. The low norm is unweighted. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Convolution

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRootWeight_sub_le_two carrierRootWeight_measurable
  carrierRootWeight_nonneg carrierRootMode_two_mul from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleConvolution
open private cylinderConvolutionRaw_measurable lintegral_cylinderPositiveConv from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderConvolution
open private carrierRescaledNorm carrierRescaledNorm_const_mul eLpNorm_cylinderMode_L1_eq
  eLpNorm_cylinderMode_L2_le from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

private local instance : SFinite phaseFrequencyMeasure := by
  unfold phaseFrequencyMeasure
  infer_instance

private theorem cylinderPositiveConv_L1 {f g : PhaseFrequency → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    eLpNorm (f ⋆ₗ[phaseFrequencyMeasure] g) 1 phaseFrequencyMeasure ≤
      eLpNorm f 1 phaseFrequencyMeasure * eLpNorm g 1 phaseFrequencyMeasure := by
  rw [eLpNorm_one_eq_lintegral_enorm
      (measurable_lconvolution phaseFrequencyMeasure hf hg).aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable]
  simpa only [enorm_eq_self] using (lintegral_cylinderPositiveConv hf hg).le

set_option maxHeartbeats 1800000 in
/-- The coefficient of the high second-factor norm is two at every order. -/
theorem exists_carrierRootMode_convolutionRaw_one (m : ℕ) :
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C < ∞ ∧ ∀ (ε : ℝ)
      {f g : PhaseFrequency → ℂ}, Measurable f → Measurable g →
      eLpNorm (carrierRootMode ε m (cylinderConvolutionRaw f g)) 1 phaseFrequencyMeasure ≤
        2 * (eLpNorm f 1 phaseFrequencyMeasure *
          eLpNorm (carrierRootMode ε m g) 1 phaseFrequencyMeasure) +
        C * (eLpNorm (carrierRootMode ε m f) 1 phaseFrequencyMeasure *
          eLpNorm g 1 phaseFrequencyMeasure) := by
  obtain ⟨C,hC,hWeight⟩ := carrierRootWeight_sub_le_two m
  refine ⟨ENNReal.ofReal C,by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hC,ENNReal.ofReal_lt_top,?_⟩
  intro ε f g hf hg
  let w := fun p => carrierRootWeight ε p ^ m
  let Vf (p : PhaseFrequency) := (w p : ℂ) * f p
  let Vg (p : PhaseFrequency) := (w p : ℂ) * g p
  let H (p : PhaseFrequency) := (w p : ℂ) * cylinderConvolutionRaw f g p
  let A := (fun p => ENNReal.ofReal 2 * ‖f p‖ₑ) ⋆ₗ[phaseFrequencyMeasure] (fun p => ‖Vg p‖ₑ)
  let B := (fun p => ENNReal.ofReal C * ‖Vf p‖ₑ) ⋆ₗ[phaseFrequencyMeasure] (fun p => ‖g p‖ₑ)
  have hW := (carrierRootWeight_measurable ε).pow_const m
  have hnon (p : PhaseFrequency) : 0 ≤ w p := pow_nonneg (carrierRootWeight_nonneg ε p) _
  have hVf : Measurable Vf := (Complex.continuous_ofReal.measurable.comp hW).mul hf
  have hVg : Measurable Vg := (Complex.continuous_ofReal.measurable.comp hW).mul hg
  have hH : Measurable H := (Complex.continuous_ofReal.measurable.comp hW).mul (cylinderConvolutionRaw_measurable hf hg)
  have hAf : Measurable (fun p => ENNReal.ofReal 2 * ‖f p‖ₑ) := measurable_const.mul hf.enorm
  have hBf : Measurable (fun p => ENNReal.ofReal C * ‖Vf p‖ₑ) := measurable_const.mul hVf.enorm
  have hpt (p : PhaseFrequency) : ‖H p‖ₑ ≤ ‖(A+B) p‖ₑ := by
    change ‖(w p : ℂ) * ∫ q, f q * g (p-q) ∂phaseFrequencyMeasure‖ₑ ≤ _
    rw [← integral_const_mul]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    simp only [A,B,Pi.add_apply,enorm_eq_self,lconvolution_def,neg_add_eq_sub]
    have hm : Measurable (fun q : PhaseFrequency => (ENNReal.ofReal 2 * ‖f q‖ₑ) * ‖Vg (p-q)‖ₑ) :=
      hAf.mul (hVg.enorm.comp (measurable_const.sub measurable_id))
    rw [← lintegral_add_left hm]
    apply lintegral_mono
    intro q
    simp only [← ofReal_norm,Vf,Vg,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (hnon p),Real.norm_of_nonneg (hnon q),
      Real.norm_of_nonneg (hnon (p-q))]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)),
      ← ENNReal.ofReal_mul (zero_le_one.trans hC),
      ← ENNReal.ofReal_mul (mul_nonneg (zero_le_one.trans hC) (mul_nonneg (hnon q) (norm_nonneg _))),
      ← ENNReal.ofReal_add
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _))
          (mul_nonneg (hnon _) (norm_nonneg _)))
        (mul_nonneg (mul_nonneg (zero_le_one.trans hC) (mul_nonneg (hnon _) (norm_nonneg _)))
          (norm_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (calc
      _ ≤ (C*w q+2*w (p-q)) * (‖f q‖ * ‖g (p-q)‖) :=
        mul_le_mul_of_nonneg_right (hWeight ε p q) (by positivity)
      _ = _ := by ring)
  change eLpNorm H 1 phaseFrequencyMeasure ≤ 2 *
    (eLpNorm f 1 phaseFrequencyMeasure * eLpNorm Vg 1 phaseFrequencyMeasure) +
    ENNReal.ofReal C * (eLpNorm Vf 1 phaseFrequencyMeasure * eLpNorm g 1 phaseFrequencyMeasure)
  have hScale {z : PhaseFrequency → ℂ} (hz : Measurable z) (b p : ℝ≥0∞) :
      eLpNorm (fun x => b * ‖z x‖ₑ) p phaseFrequencyMeasure ≤ b * eLpNorm z p phaseFrequencyMeasure :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (measurable_const.mul hz.enorm).aestronglyMeasurable
      (.of_forall (by simp))
  refine (eLpNorm_mono_enorm hH.aestronglyMeasurable hpt).trans
    ((eLpNorm_add_le (p := 1) le_rfl).trans (add_le_add ?_ ?_))
  · change eLpNorm A 1 phaseFrequencyMeasure ≤ _
    refine (cylinderPositiveConv_L1 hAf hVg.enorm).trans ?_
    rw [eLpNorm_enorm _ hVg.aestronglyMeasurable, ← mul_assoc]
    exact mul_le_mul_left (by simpa only [ENNReal.ofReal_ofNat] using hScale hf (ENNReal.ofReal 2) 1) _
  · change eLpNorm B 1 phaseFrequencyMeasure ≤ _
    refine (cylinderPositiveConv_L1 hBf hg.enorm).trans ?_
    rw [eLpNorm_enorm _ hg.aestronglyMeasurable, ← mul_assoc]
    exact mul_le_mul_left (hScale hVf (ENNReal.ofReal C) 1) _


private theorem cylinderConvolutionRaw_ae_modeProduct_one {f g : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l))
    (hf₁ : modeSourceNorm 0 1 f < ∞) (hg₁ : modeSourceNorm 0 1 g < ∞) :
    cylinderConvolutionRaw (fun q => f q.1 q.2) (fun q => g q.1 q.2) =ᵐ[phaseFrequencyMeasure]
      fun p => modeProduct f g p.1 p.2 := by
  let F (q : PhaseFrequency) := f q.1 q.2
  let G (q : PhaseFrequency) := g q.1 q.2
  have hF : Measurable F := measurable_from_prod_countable_right hf
  have hG : Measurable G := measurable_from_prod_countable_right hg
  let K := (fun q => ‖F q‖ₑ) ⋆ₗ[phaseFrequencyMeasure] (fun q => ‖G q‖ₑ)
  have hK : Measurable K := measurable_lconvolution phaseFrequencyMeasure hF.enorm hG.enorm
  have hFin : (∫⁻ p, K p ∂phaseFrequencyMeasure) < ∞ := by
    rw [show K = _ from rfl, lintegral_cylinderPositiveConv hF.enorm hG.enorm]
    simp only [← eLpNorm_one_eq_lintegral_enorm hF.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_enorm hG.aestronglyMeasurable, F, G,
      eLpNorm_cylinderMode_L1_eq _ hf, eLpNorm_cylinderMode_L1_eq _ hg]
    exact ENNReal.mul_lt_top hf₁ hg₁
  filter_upwards [ae_lt_top hK hFin.ne] with p hp
  let H (q : PhaseFrequency) := F q * G (p - q)
  have hH : Integrable H phaseFrequencyMeasure := by
    refine ⟨(hF.mul (hG.comp (measurable_const.sub measurable_id))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simpa only [K, H, lconvolution_def, neg_add_eq_sub, enorm_mul] using hp
  change (∫ q, H q ∂(Measure.count : Measure ℤ).prod volume) = _
  rw [integral_prod H hH, integral_countable hH.integral_prod_left]
  simp only [count_real_singleton, one_smul]
  rfl

abbrev affineFrozenNorm (ε : ℝ) (m : ℕ) (f : ModeDensity) : ℝ≥0∞ :=
  eLpNorm (cylinderRescaledMode ε m f) 1 phaseFrequencyMeasure

private theorem normalizedModeProduct_rescaled_eq {f g : ModeDensity}
    (ε : ℝ) (m : ℕ) (p : ℝ≥0∞)
    (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l))
    (hf₁ : modeSourceNorm 0 1 f < ∞) (hg₁ : modeSourceNorm 0 1 g < ∞) :
    eLpNorm (cylinderRescaledMode ε m (normalizedModeProduct f g)) p phaseFrequencyMeasure =
      ‖(auxFourierNormalization : ℂ)‖ₑ *
        eLpNorm (carrierRootMode ε (2*m) (cylinderConvolutionRaw
          (fun q => f q.1 q.2) (fun q => g q.1 q.2))) p phaseFrequencyMeasure := by
  rw [carrierRootMode_two_mul, ← eLpNorm_const_smul]
  apply eLpNorm_congr_ae
  filter_upwards [cylinderConvolutionRaw_ae_modeProduct_one hf hg hf₁ hg₁] with q hq
  simp only [cylinderRescaledMode, normalizedModeProduct, Pi.smul_apply, smul_eq_mul]
  rw [hq, mul_left_comm]

/-- The same finite order-dependent constant works for the high
frozen L¹ norm and the high increment L² norm. -/
theorem exists_affineFrozen_fixed_scale_products (m : ℕ) :
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C < ∞ ∧
      ∀ (ε : ℝ) {f g : ModeDensity},
        (∀ l, Measurable (f l)) → (∀ l, Measurable (g l)) →
        modeSourceNorm 0 1 f < ∞ → modeSourceNorm 0 1 g < ∞ →
        affineFrozenNorm ε m (normalizedModeProduct f g) ≤
          ‖(auxFourierNormalization : ℂ)‖ₑ *
            (2 * (modeSourceNorm 0 1 f * affineFrozenNorm ε m g) +
              C * (affineFrozenNorm ε m f * modeSourceNorm 0 1 g)) ∧
        carrierRescaledNorm ε m (normalizedModeProduct f g) ≤
          ‖(auxFourierNormalization : ℂ)‖ₑ *
            (2 * (modeSourceNorm 0 1 f * carrierRescaledNorm ε m g) +
              C * (affineFrozenNorm ε m f *
                eLpNorm (fun q : PhaseFrequency => g q.1 q.2) 2 phaseFrequencyMeasure)) ∧
        carrierRescaledNorm ε m (normalizedModeProduct g f) ≤
          ‖(auxFourierNormalization : ℂ)‖ₑ *
            (2 * (modeSourceNorm 0 1 f * carrierRescaledNorm ε m g) +
              C * (affineFrozenNorm ε m f *
                eLpNorm (fun q : PhaseFrequency => g q.1 q.2) 2 phaseFrequencyMeasure)) := by
  obtain ⟨C₁,hC₁,hC₁fin,hConv₁⟩ := exists_carrierRootMode_convolutionRaw_one (2*m)
  obtain ⟨C₂,_,hC₂fin,hConv₂⟩ := exists_carrierRootMode_convolutionRaw_frozen_one_sided (2*m)
  refine ⟨max C₁ C₂,hC₁.trans (le_max_left ..),max_lt hC₁fin hC₂fin,?_⟩
  intro ε f g hf hg hf₁ hg₁
  have hfm : Measurable (fun q : PhaseFrequency => f q.1 q.2) :=
    measurable_from_prod_countable_right hf
  have hgm : Measurable (fun q : PhaseFrequency => g q.1 q.2) :=
    measurable_from_prod_countable_right hg
  have hOne := hConv₁ ε hfm hgm
  have hTwo := hConv₂ ε hfm hgm
  simp only [carrierRootMode_two_mul, eLpNorm_cylinderMode_L1_eq _ hf,
    eLpNorm_cylinderMode_L1_eq _ hg] at hOne hTwo
  refine ⟨?_, ?_, ?_⟩
  · rw [affineFrozenNorm, normalizedModeProduct_rescaled_eq ε m 1 hf hg hf₁ hg₁,
      carrierRootMode_two_mul]
    exact mul_le_mul' le_rfl (hOne.trans
      (add_le_add le_rfl (mul_le_mul' (le_max_left ..) le_rfl)))
  · unfold carrierRescaledNorm
    rw [normalizedModeProduct_rescaled_eq ε m 2 hf hg hf₁ hg₁, carrierRootMode_two_mul]
    exact mul_le_mul' le_rfl (hTwo.trans
      (add_le_add le_rfl (mul_le_mul' (le_max_right ..) le_rfl)))
  · unfold carrierRescaledNorm
    rw [normalizedModeProduct_rescaled_eq ε m 2 hg hf hg₁ hf₁, cylinderConvolutionRaw_comm,
      carrierRootMode_two_mul]
    exact mul_le_mul' le_rfl (hTwo.trans
      (add_le_add le_rfl (mul_le_mul' (le_max_right ..) le_rfl)))

abbrev affineOrdinaryNorm (f : ModeDensity) : ℝ≥0∞ :=
  eLpNorm (fun q : PhaseFrequency => f q.1 q.2) 2 phaseFrequencyMeasure

theorem affineOrdinaryNorm_normalizedModeProduct {f g : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l))
    (hfl : modeSourceNorm 0 1 f < ∞) (hgl : modeSourceNorm 0 1 g < ∞) :
    affineOrdinaryNorm (normalizedModeProduct f g) ≤
      ‖(auxFourierNormalization : ℂ)‖ₑ * (modeSourceNorm 0 1 f * affineOrdinaryNorm g) := by
  have hZero (v : ModeDensity) : cylinderRescaledMode 0 0 v = fun q => v q.1 q.2 := by
    funext q
    simp [cylinderRescaledMode]
  unfold affineOrdinaryNorm
  rw [← hZero, normalizedModeProduct_rescaled_eq 0 0 2 hf hg hfl hgl,
    carrierRootMode_two_mul, hZero]
  refine mul_le_mul' le_rfl ?_
  rw [← eLpNorm_cylinderMode_L1_eq _ hf]
  exact cylinderConvolutionRaw_bound
    (measurable_from_prod_countable_right hf) (measurable_from_prod_countable_right hg)

theorem affineOrdinaryNorm_normalizedModeProduct_right {f g : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l))
    (hfl : modeSourceNorm 0 1 f < ∞) (hgl : modeSourceNorm 0 1 g < ∞) :
    affineOrdinaryNorm (normalizedModeProduct g f) ≤
      ‖(auxFourierNormalization : ℂ)‖ₑ * (modeSourceNorm 0 1 f * affineOrdinaryNorm g) := by
  refine le_trans (le_of_eq ?_) (affineOrdinaryNorm_normalizedModeProduct hf hg hfl hgl)
  apply eLpNorm_congr_ae
  filter_upwards [cylinderConvolutionRaw_ae_modeProduct_one hf hg hfl hgl,
    cylinderConvolutionRaw_ae_modeProduct_one hg hf hgl hfl] with q h₁ h₂
  have he := h₂.symm.trans ((congrFun (cylinderConvolutionRaw_comm _ _) q).trans h₁)
  simp only [normalizedModeProduct, he]

theorem exists_affineRescaled_product (m : ℕ) :
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C < ∞ ∧
      ∀ (ε : ℝ) {f g : ModeDensity},
        (∀ l, Measurable (f l)) → (∀ l, Measurable (g l)) →
        modeSourceNorm 0 1 f < ∞ → modeSourceNorm 0 1 g < ∞ →
        carrierRescaledNorm ε m (normalizedModeProduct f g) ≤
          ‖(auxFourierNormalization : ℂ)‖ₑ *
            (2 * (modeSourceNorm 0 1 f * carrierRescaledNorm ε m g) +
              C * (modeSourceNorm 0 1 g * carrierRescaledNorm ε m f)) := by
  obtain ⟨C,hC,hCfin,hConv⟩ := exists_carrierRescaledMode_convolutionRaw_one_sided m
  refine ⟨C,hC,hCfin,?_⟩
  intro ε f g hf hg hf₁ hg₁
  unfold carrierRescaledNorm
  rw [normalizedModeProduct_rescaled_eq ε m 2 hf hg hf₁ hg₁, carrierRootMode_two_mul]
  refine mul_le_mul' le_rfl ?_
  rw [← eLpNorm_cylinderMode_L1_eq _ hf, ← eLpNorm_cylinderMode_L1_eq _ hg]
  exact hConv ε (measurable_from_prod_countable_right hf) (measurable_from_prod_countable_right hg)

end QG.Scalar.Geometry.AuxiliaryPrice
