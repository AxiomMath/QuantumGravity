import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTameConvolution

/-! The rescaled L² cost of each positive Taylor monomial is linear
in the high configuration norm. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

private abbrev carrierRescaledNorm (ε : ℝ) (m : ℕ) (f : ModeDensity) : ℝ≥0∞ :=
  eLpNorm (cylinderRescaledMode ε m f) 2 phaseFrequencyMeasure

private theorem eLpNorm_cylinderMode_L1_eq (f : ModeDensity) (hf : ∀ l, Measurable (f l)) :
    eLpNorm (fun p : PhaseFrequency => f p.1 p.2) 1 phaseFrequencyMeasure = modeSourceNorm 0 1 f := by
  have hm : Measurable (fun p : PhaseFrequency => f p.1 p.2) := measurable_from_prod_countable_right hf
  unfold modeSourceNorm
  rw [eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable, phaseFrequencyMeasure,
    lintegral_prod _ hm.enorm.aemeasurable, lintegral_count]
  apply tsum_congr
  intro l
  have h₀ : weightedMode 0 f l = f l := by
    funext k
    simp [weightedMode, auxModeWeight]
  rw [h₀, eLpNorm_one_eq_lintegral_enorm (hf l).aestronglyMeasurable]

private theorem eLpNorm_cylinderMode_L2_le (ε : ℝ) (m : ℕ) {f : ModeDensity} (hf : ∀ l, Measurable (f l)) :
    eLpNorm (fun p : PhaseFrequency => f p.1 p.2) 2 phaseFrequencyMeasure ≤ carrierRescaledNorm ε m f := by
  refine eLpNorm_mono (measurable_from_prod_countable_right hf).aestronglyMeasurable fun p => ?_
  let W : ℝ := 1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2
  have hW : 1 ≤ W := by dsimp [W]; nlinarith [sq_nonneg (p.1 : ℝ), mul_nonneg (sq_nonneg ε) (sq_nonneg ‖p.2‖)]
  change ‖f p.1 p.2‖ ≤ ‖(↑(W^m) : ℂ) * f p.1 p.2‖
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hW) _)]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hW)

private theorem carrierRescaledNorm_const_mul (ε : ℝ) (m : ℕ) (a : ℂ) (f : ModeDensity) :
    carrierRescaledNorm ε m (fun l k => a * f l k) = ‖a‖ₑ * carrierRescaledNorm ε m f := by
  rw [← eLpNorm_const_smul]
  change eLpNorm (cylinderRescaledMode ε m (fun l k => a * f l k)) 2 phaseFrequencyMeasure = _
  congr 1
  funext p
  simp only [cylinderRescaledMode, Pi.smul_apply, smul_eq_mul]
  ring

theorem carrierRescaledNorm_normalizedModeProduct_le (ε : ℝ) (m : ℕ) {f g : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l)) (hf₁ : modeSourceNorm 0 1 f < ∞)
    (hg₂ : carrierRescaledNorm ε m g < ∞) :
    carrierRescaledNorm ε m (normalizedModeProduct f g) ≤
      (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^m)) *
        (modeSourceNorm 0 1 f * carrierRescaledNorm ε m g +
          modeSourceNorm 0 1 g * carrierRescaledNorm ε m f) := by
  let F (p : PhaseFrequency) := f p.1 p.2
  let G (p : PhaseFrequency) := g p.1 p.2
  have hF : Measurable F := measurable_from_prod_countable_right hf
  have hG : Measurable G := measurable_from_prod_countable_right hg
  have hF₁ : MemLp F 1 phaseFrequencyMeasure :=
    (eLpNorm_cylinderMode_L1_eq f hf).trans_lt hf₁
  have hG₂ : MemLp G 2 phaseFrequencyMeasure := (eLpNorm_cylinderMode_L2_le ε m hg).trans_lt hg₂
  have he := cylinderConvolutionRaw_ae_modeProduct hF hG hF₁ hG₂
  unfold normalizedModeProduct
  rw [carrierRescaledNorm_const_mul, mul_assoc]
  apply mul_le_mul_right
  have heL :
      carrierRescaledNorm ε m (modeProduct f g) =
        carrierRescaledNorm ε m (fun l k => cylinderConvolutionRaw F G (l,k)) := by
    apply eLpNorm_congr_ae
    filter_upwards [he] with p hp
    change cylinderConvolutionRaw F G (p.1,p.2) = modeProduct f g p.1 p.2 at hp
    simp only [cylinderRescaledMode, hp]
  rw [heL]
  have hn := eLpNorm_cylinderRescaledMode_convolutionRaw_tame_le ε m hF hG
  simpa only [show eLpNorm F 1 phaseFrequencyMeasure = modeSourceNorm 0 1 f from eLpNorm_cylinderMode_L1_eq f hf,
    show eLpNorm G 1 phaseFrequencyMeasure = modeSourceNorm 0 1 g from eLpNorm_cylinderMode_L1_eq g hg]
      using hn

set_option maxHeartbeats 1800000 in
/-- The degree-`n+1` monomial costs `n+1` choices of the factor
carrying the high norm. The other factors cost unweighted Fourier L¹. -/
theorem carrierRescaledNorm_modeMonomial_le {n : ℕ} (ε : ℝ) (m : ℕ)
    {f : Fin (n+1) → ModeDensity} {h H : ℝ≥0∞} (hh : h < ∞) (hH : H < ∞)
    (hf : ∀ i l, Measurable (f i l))
    (h₁ : ∀ i, modeSourceNorm 0 1 (f i) ≤ h)
    (h₂ : ∀ i, carrierRescaledNorm ε m (f i) ≤ H) :
    carrierRescaledNorm ε m (modeMonomial n f) ≤
      ((n+1 : ℕ) : ℝ≥0∞) *
        ((‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^m)) ^ n * h^n * H) := by
  let C := ‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^m)
  have hC : C < ∞ := ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top
  change _ ≤ ((n+1 : ℕ) : ℝ≥0∞) * (C^n * h^n * H)
  induction n with
  | zero => simpa [modeMonomial] using h₂ 0
  | succ n ih =>
    let g := modeMonomial n (fun i => f i.succ)
    have hg : ∀ l, Measurable (g l) := modeMonomial_measurable (fun i => hf i.succ)
    have hL₁ : modeSourceNorm 0 1 g ≤ C^n * h^(n+1) := by
      have hC' : ‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((2 : ℝ)^0) ≤ C := by
        unfold C
        refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
        rw [pow_zero]
        exact one_le_pow₀ (by norm_num)
      refine (modeMonomial_L1 (s := 0) (fun i => hf i.succ)).trans (mul_le_mul' (pow_le_pow_left' hC' _) ?_)
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (Finset.prod_le_prod (s := (Finset.univ : Finset (Fin (n+1)))) (fun i _ => h₁ i.succ))
    have hL₂ : carrierRescaledNorm ε m g ≤ ((n+1 : ℕ) : ℝ≥0∞) * (C^n * h^n * H) :=
      ih (fun i => hf i.succ) (fun i => h₁ i.succ) (fun i => h₂ i.succ)
    have hg₂ : carrierRescaledNorm ε m g < ∞ := hL₂.trans_lt (ENNReal.mul_lt_top
      (ENNReal.natCast_lt_top _) (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top hC)
        (ENNReal.pow_lt_top hh)) hH))
    change carrierRescaledNorm ε m (normalizedModeProduct (f 0) g) ≤ _
    refine (carrierRescaledNorm_normalizedModeProduct_le ε m (hf 0) hg ((h₁ 0).trans_lt hh) hg₂).trans ?_
    refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul' (h₁ 0) hL₂) (mul_le_mul' hL₁ (h₂ 0)))).trans_eq ?_
    change C * (h * (((n+1 : ℕ) : ℝ≥0∞) * (C^n*h^n*H)) + C^n*h^(n+1)*H) =
      ((n+1+1 : ℕ) : ℝ≥0∞) * (C^(n+1) * h^(n+1) * H)
    rw [pow_succ C, pow_succ h]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

end QG.Scalar.Geometry.AuxiliaryPrice
