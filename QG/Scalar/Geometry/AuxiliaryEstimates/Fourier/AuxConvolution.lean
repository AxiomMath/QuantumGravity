import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxWeights
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.LConvolution

/-! Spatial Young estimates on Lebesgue measure for the nonnegative
majorants of weighted Fourier convolutions. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

private theorem lintegral_spatialConv {F G : Space3 → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ k, (F ⋆ₗ G) k) = (∫⁻ k, F k) * (∫⁻ k, G k) := by
  simp only [lconvolution_def, neg_add_eq_sub]
  rw [lintegral_lintegral_swap (by fun_prop)]
  have hl (y : Space3) :
      (∫⁻ x, F y * G (x-y)) = F y * ∫⁻ x, G x := by
    rw [lintegral_const_mul _ (by fun_prop)]
    congr 1
    exact (measurePreserving_add_right (volume : Measure Space3) (-y)).lintegral_comp hG
  simp_rw [hl, lintegral_mul_const _ hF]

theorem spatialConv_L1 {F G : Space3 → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    eLpNorm (F ⋆ₗ G) 1 volume = eLpNorm F 1 volume * eLpNorm G 1 volume := by
  rw [eLpNorm_one_eq_lintegral_enorm (measurable_lconvolution volume hF hG).aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_enorm hF.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_enorm hG.aestronglyMeasurable]
  simpa only [enorm_eq_self] using lintegral_spatialConv hF hG

private theorem eLpNorm_two_sq {F : Space3 → ℝ≥0∞} (hF : Measurable F) :
    eLpNorm F 2 volume ^ 2 = ∫⁻ k, F k ^ 2 := by
  rw [← ENNReal.rpow_natCast, eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top
    hF.aestronglyMeasurable, eLpNorm', ← ENNReal.rpow_mul]
  rw [show (1 / (2 : ℝ≥0∞).toReal) * (↑(2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  simp only [enorm_eq_self, ENNReal.toReal_ofNat]
  congr 1
  funext k
  exact ENNReal.rpow_natCast (F k) 2

private theorem spatialConv_sq_le {F G : Space3 → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) (k : Space3) :
    (F ⋆ₗ G) k ^ 2 ≤ (∫⁻ x, F x) * (F ⋆ₗ (fun x => G x ^ 2)) k := by
  let f := fun x : Space3 => F x ^ (1/2 : ℝ)
  let g := fun x : Space3 => F x ^ (1/2 : ℝ) * G (-x+k)
  have hm : Measurable f := by unfold f; fun_prop
  have hn : Measurable g := by unfold g; fun_prop
  have hf (x : Space3) : f x ^ (2 : ℝ) = F x := by
    dsimp only [f]
    rw [← ENNReal.rpow_mul]
    norm_num
  have hg (x : Space3) : g x ^ (2 : ℝ) = F x * G (-x+k)^2 := by
    change (f x * G (-x+k)) ^ (2 : ℝ) = _
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hf]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  have hfg (x : Space3) : f x * g x = F x * G (-x+k) := by
    change f x * (f x * G (-x+k)) = _
    rw [← mul_assoc, ← pow_two, ← ENNReal.rpow_natCast]
    exact congrArg (fun v => v * G (-x+k)) (by exact hf x)
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure Space3)
    Real.HolderConjugate.two_two hm.aemeasurable hn.aemeasurable
  change (∫⁻ x, f x * g x) ≤ _ at hh
  simp_rw [hf, hg, hfg] at hh
  rw [← ENNReal.rpow_natCast]
  refine (ENNReal.rpow_le_rpow hh (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num [lconvolution_def]

theorem spatialConv_L2 {F G : Space3 → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    eLpNorm (F ⋆ₗ G) 2 volume ≤ eLpNorm F 1 volume * eLpNorm G 2 volume := by
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  rw [mul_pow, eLpNorm_two_sq (measurable_lconvolution volume hF hG), eLpNorm_two_sq hG,
    eLpNorm_one_eq_lintegral_enorm hF.aestronglyMeasurable]
  simp only [enorm_eq_self]
  refine (lintegral_mono (spatialConv_sq_le hF hG)).trans_eq ?_
  rw [lintegral_const_mul _ (measurable_lconvolution volume hF (hG.pow_const 2)),
    lintegral_spatialConv hF (hG.pow_const 2), pow_two, mul_assoc]

theorem spatialConv_pointwise {F G : Space3 → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (k : Space3) :
    (F ⋆ₗ G) k ≤ eLpNorm F 2 volume * eLpNorm G 2 volume := by
  have hpres := (volume : Measure Space3).measurePreserving_sub_left k
  have hcomp : Measurable (fun x : Space3 => G (k-x)) := by fun_prop
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure Space3)
    Real.HolderConjugate.two_two hF.aemeasurable hcomp.aemeasurable
  simp_rw [lconvolution_def, neg_add_eq_sub]
  refine hh.trans_eq ?_
  rw [← eLpNorm_comp_measurePreserving hG.aestronglyMeasurable hpres]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hF.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (show AEStronglyMeasurable (G ∘ fun x : Space3 => k-x) volume from
        hcomp.aestronglyMeasurable)]
  norm_num [enorm_eq_self]

theorem spatialConv_Linfty {F G : Space3 → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    eLpNorm (F ⋆ₗ G) ∞ volume ≤ eLpNorm F 2 volume * eLpNorm G 2 volume := by
  rw [eLpNorm_exponent_top (measurable_lconvolution volume hF hG).aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  exact Eventually.of_forall (fun k => by
    simpa only [enorm_eq_self] using spatialConv_pointwise hF hG k)

theorem spatialConv_L1_Linfty {F G : Space3 → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) :
    eLpNorm (F ⋆ₗ G) ∞ volume ≤ eLpNorm F 1 volume * eLpNorm G ∞ volume := by
  rw [eLpNorm_exponent_top (measurable_lconvolution volume hF hG).aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_enorm hF.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  refine Eventually.of_forall fun k => ?_
  have hGae : ∀ᵐ x ∂volume, G x ≤ eLpNorm G ∞ volume := by
    filter_upwards [ae_le_eLpNormEssSup (f := G) (μ := volume)] with x hx
    simpa only [enorm_eq_self] using hx.trans eLpNormEssSup_le_eLpNorm_top
  have hGshift := ((volume : Measure Space3).measurePreserving_sub_left k).quasiMeasurePreserving.ae hGae
  simp only [enorm_eq_self, lconvolution_def, neg_add_eq_sub]
  rw [← lintegral_mul_const _ hF]
  apply lintegral_mono_ae
  filter_upwards [hGshift] with x hx
  exact mul_le_mul_right hx _

end QG.Scalar.Geometry.AuxiliaryPrice
