import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderEnergy
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.LConvolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Young's inequality on the full counting-times-Lebesgue cylinder.
There is no cutoff or carrier dependence in the convolution bound. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal Convolution InnerProductSpace ComplexConjugate

namespace QG.Scalar.Geometry.AuxiliaryPrice

local instance cylinderConvolutionSFinite : SFinite phaseFrequencyMeasure := by
  unfold phaseFrequencyMeasure
  infer_instance

local instance cylinderConvolutionAddRightInvariant : phaseFrequencyMeasure.IsAddRightInvariant := by
  unfold phaseFrequencyMeasure
  infer_instance

local instance cylinderConvolutionAddLeftInvariant : phaseFrequencyMeasure.IsAddLeftInvariant := by
  unfold phaseFrequencyMeasure
  infer_instance

local instance cylinderConvolutionNegInvariant : phaseFrequencyMeasure.IsNegInvariant := by
  constructor
  change ((Measure.count : Measure ℤ).prod (volume : Measure Space3)).map
    (Prod.map Neg.neg Neg.neg) = _
  rw [← Measure.map_prod_map _ _ measurable_neg measurable_neg]
  simp only [Measure.map_neg_eq_self]
  rfl


private theorem lintegral_cylinderPositiveConv {F G : PhaseFrequency → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ k, (F ⋆ₗ[phaseFrequencyMeasure] G) k ∂phaseFrequencyMeasure) = (∫⁻ k, F k ∂phaseFrequencyMeasure) * (∫⁻ k, G k ∂phaseFrequencyMeasure) := by
  simp only [lconvolution_def, neg_add_eq_sub]
  rw [lintegral_lintegral_swap (by fun_prop)]
  have hl (y : PhaseFrequency) :
      (∫⁻ x, F y * G (x-y) ∂phaseFrequencyMeasure) = F y * ∫⁻ x, G x ∂phaseFrequencyMeasure := by
    rw [lintegral_const_mul _ (by fun_prop)]
    congr 1
    exact (measurePreserving_add_right phaseFrequencyMeasure (-y)).lintegral_comp hG
  simp_rw [hl, lintegral_mul_const _ hF]

private theorem eLpNorm_two_sq {F : PhaseFrequency → ℝ≥0∞} (hF : Measurable F) :
    eLpNorm F 2 phaseFrequencyMeasure ^ 2 = ∫⁻ k, F k ^ 2 ∂phaseFrequencyMeasure := by
  rw [← ENNReal.rpow_natCast, eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top
    hF.aestronglyMeasurable, eLpNorm', ← ENNReal.rpow_mul]
  rw [show (1 / (2 : ℝ≥0∞).toReal) * (↑(2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  simp only [enorm_eq_self, ENNReal.toReal_ofNat]
  congr 1
  funext k
  exact ENNReal.rpow_natCast (F k) 2

private theorem cylinderPositiveConv_sq_le {F G : PhaseFrequency → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) (k : PhaseFrequency) :
    (F ⋆ₗ[phaseFrequencyMeasure] G) k ^ 2 ≤ (∫⁻ x, F x ∂phaseFrequencyMeasure) * (F ⋆ₗ[phaseFrequencyMeasure] (fun x => G x ^ 2)) k := by
  let f := fun x : PhaseFrequency => F x ^ (1/2 : ℝ)
  let g := fun x : PhaseFrequency => F x ^ (1/2 : ℝ) * G (-x+k)
  have hm : Measurable f := by unfold f; fun_prop
  have hn : Measurable g := by unfold g; fun_prop
  have hf (x : PhaseFrequency) : f x ^ (2 : ℝ) = F x := by
    dsimp only [f]
    rw [← ENNReal.rpow_mul]
    norm_num
  have hg (x : PhaseFrequency) : g x ^ (2 : ℝ) = F x * G (-x+k)^2 := by
    change (f x * G (-x+k)) ^ (2 : ℝ) = _
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hf]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  have hfg (x : PhaseFrequency) : f x * g x = F x * G (-x+k) := by
    change f x * (f x * G (-x+k)) = _
    rw [← mul_assoc, ← pow_two, ← ENNReal.rpow_natCast]
    exact congrArg (fun v => v * G (-x+k)) (by exact hf x)
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq phaseFrequencyMeasure
    Real.HolderConjugate.two_two hm.aemeasurable hn.aemeasurable
  change (∫⁻ x, f x * g x ∂phaseFrequencyMeasure) ≤ _ at hh
  simp_rw [hf, hg, hfg] at hh
  rw [← ENNReal.rpow_natCast]
  refine (ENNReal.rpow_le_rpow hh (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num [lconvolution_def]

theorem cylinderPositiveConv_L2 {F G : PhaseFrequency → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    eLpNorm (F ⋆ₗ[phaseFrequencyMeasure] G) 2 phaseFrequencyMeasure ≤ eLpNorm F 1 phaseFrequencyMeasure * eLpNorm G 2 phaseFrequencyMeasure := by
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  rw [mul_pow, eLpNorm_two_sq (measurable_lconvolution phaseFrequencyMeasure hF hG), eLpNorm_two_sq hG,
    eLpNorm_one_eq_lintegral_enorm hF.aestronglyMeasurable]
  simp only [enorm_eq_self]
  refine (lintegral_mono (cylinderPositiveConv_sq_le hF hG)).trans_eq ?_
  rw [lintegral_const_mul _ (measurable_lconvolution phaseFrequencyMeasure hF (hG.pow_const 2)),
    lintegral_cylinderPositiveConv hF (hG.pow_const 2), pow_two, mul_assoc]

def cylinderConvolutionRaw (f g : PhaseFrequency → ℂ) : PhaseFrequency → ℂ :=
  f ⋆[ContinuousLinearMap.mul ℂ ℂ, phaseFrequencyMeasure] g

private theorem cylinderConvolutionRaw_measurable {f g : PhaseFrequency → ℂ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (cylinderConvolutionRaw f g) := by
  have hm : Measurable (fun p : PhaseFrequency × PhaseFrequency => f p.2 * g (p.1 - p.2)) :=
    (hf.comp measurable_snd).mul (hg.comp (measurable_fst.sub measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := phaseFrequencyMeasure)).measurable

/-- The full cylinder L¹ times L² Young inequality for complex convolution. -/
theorem cylinderConvolutionRaw_bound {f g : PhaseFrequency → ℂ} (hf : Measurable f) (hg : Measurable g) :
    eLpNorm (cylinderConvolutionRaw f g) 2 phaseFrequencyMeasure ≤
      eLpNorm f 1 phaseFrequencyMeasure * eLpNorm g 2 phaseFrequencyMeasure := by
  let a (x : PhaseFrequency) := ‖f x‖ₑ
  let b (x : PhaseFrequency) := ‖g x‖ₑ
  have hpt (x : PhaseFrequency) : ‖cylinderConvolutionRaw f g x‖ₑ ≤ (a ⋆ₗ[phaseFrequencyMeasure] b) x := by
    change ‖∫ y, f y * g (x - y) ∂phaseFrequencyMeasure‖ₑ ≤ _
    refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
    simp only [lconvolution_def, neg_add_eq_sub, enorm_mul, a, b]
  refine (eLpNorm_mono_enorm_ae (g := a ⋆ₗ[phaseFrequencyMeasure] b) (cylinderConvolutionRaw_measurable hf hg).aestronglyMeasurable
    (Eventually.of_forall (fun x => by simpa only [enorm_eq_self] using hpt x))).trans ?_
  simpa only [a, b, eLpNorm_enorm _ hf.aestronglyMeasurable, eLpNorm_enorm _ hg.aestronglyMeasurable]
    using cylinderPositiveConv_L2 hf.enorm hg.enorm

theorem cylinderConvolutionRaw_exists_ae {f g : PhaseFrequency → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    (hfp : MemLp f 1 phaseFrequencyMeasure) (hgp : MemLp g 2 phaseFrequencyMeasure) :
    ∀ᵐ x ∂phaseFrequencyMeasure, ConvolutionExistsAt f g x (ContinuousLinearMap.mul ℂ ℂ) phaseFrequencyMeasure := by
  let a (x : PhaseFrequency) := ‖f x‖ₑ
  let b (x : PhaseFrequency) := ‖g x‖ₑ
  let K := a ⋆ₗ[phaseFrequencyMeasure] b
  have hK : Measurable K := measurable_lconvolution phaseFrequencyMeasure hf.enorm hg.enorm
  have hKn : eLpNorm K 2 phaseFrequencyMeasure < ∞ := by
    refine (cylinderPositiveConv_L2 hf.enorm hg.enorm).trans_lt ?_
    rw [eLpNorm_enorm _ hf.aestronglyMeasurable, eLpNorm_enorm _ hg.aestronglyMeasurable]
    exact ENNReal.mul_lt_top hfp.eLpNorm_lt_top hgp.eLpNorm_lt_top
  have hKi : (∫⁻ x, K x ^ (2 : ℕ) ∂phaseFrequencyMeasure) ≠ ∞ := by
    rw [← eLpNorm_two_sq hK]
    exact (ENNReal.pow_lt_top hKn).ne
  filter_upwards [ae_lt_top (hK.pow_const 2) hKi] with x hx
  have hx' : K x < ∞ := by
    by_contra! h
    rw [top_le_iff.mp h, ENNReal.top_pow two_ne_zero] at hx
    exact lt_irrefl _ hx
  change Integrable (fun y => f y * g (x - y)) phaseFrequencyMeasure
  refine ⟨(hf.mul (hg.comp (measurable_const.sub measurable_id))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simpa only [K, a, b, lconvolution_def, neg_add_eq_sub, enorm_mul] using hx'

theorem cylinderConvolutionRaw_comm (f g : PhaseFrequency → ℂ) :
    cylinderConvolutionRaw f g = cylinderConvolutionRaw g f := by
  apply convolution_symm
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  exact mul_comm _ _

theorem cylinderConvolutionRaw_bound_right {f g : PhaseFrequency → ℂ} (hf : Measurable f)
    (hg : Measurable g) :
    eLpNorm (cylinderConvolutionRaw f g) 2 phaseFrequencyMeasure ≤
      eLpNorm f 2 phaseFrequencyMeasure * eLpNorm g 1 phaseFrequencyMeasure := by
  rw [cylinderConvolutionRaw_comm, mul_comm]
  exact cylinderConvolutionRaw_bound hg hf

theorem cylinderConvolutionRaw_exists_ae_right {f g : PhaseFrequency → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    (hfp : MemLp f 2 phaseFrequencyMeasure) (hgp : MemLp g 1 phaseFrequencyMeasure) :
    ∀ᵐ x ∂phaseFrequencyMeasure, ConvolutionExistsAt f g x (ContinuousLinearMap.mul ℂ ℂ) phaseFrequencyMeasure := by
  filter_upwards [cylinderConvolutionRaw_exists_ae hg hf hgp hfp] with p hp
  exact hp.integrable_swap.congr (Eventually.of_forall fun q => mul_comm _ _)

/-- The convolution over counting times Lebesgue measure is the same
convolution computed as a sum of spatial convolutions over the harmonics. -/
theorem cylinderConvolutionRaw_ae_modeProduct {f g : ModeDensity}
    (hf : Measurable (fun p : PhaseFrequency => f p.1 p.2))
    (hg : Measurable (fun p : PhaseFrequency => g p.1 p.2))
    (hfp : MemLp (fun p : PhaseFrequency => f p.1 p.2) 1 phaseFrequencyMeasure)
    (hgp : MemLp (fun p : PhaseFrequency => g p.1 p.2) 2 phaseFrequencyMeasure) :
    cylinderConvolutionRaw (fun p => f p.1 p.2) (fun p => g p.1 p.2) =ᵐ[phaseFrequencyMeasure]
      fun p => modeProduct f g p.1 p.2 := by
  filter_upwards [cylinderConvolutionRaw_exists_ae hf hg hfp hgp] with p hp
  let H (y : PhaseFrequency) := f y.1 y.2 * g (p.1 - y.1) (p.2 - y.2)
  have hH : Integrable H ((Measure.count : Measure ℤ).prod (volume : Measure Space3)) := hp
  change (∫ y, H y ∂(Measure.count : Measure ℤ).prod volume) = _
  rw [integral_prod H hH, integral_countable hH.integral_prod_left]
  simp only [count_real_singleton, one_smul]
  rfl

abbrev CylinderL1 := Lp ℂ 1 phaseFrequencyMeasure

private theorem cylinderConvolution_memLp (f : CylinderL1) (g : CylinderL2) :
    MemLp (cylinderConvolutionRaw f g) 2 phaseFrequencyMeasure :=
  (cylinderConvolutionRaw_bound (Lp.stronglyMeasurable f).measurable (Lp.stronglyMeasurable g).measurable).trans_lt
    (ENNReal.mul_lt_top (Lp.memLp f).eLpNorm_lt_top (Lp.memLp g).eLpNorm_lt_top)

private def cylinderConvolutionLp (f : CylinderL1) (g : CylinderL2) : CylinderL2 :=
  (cylinderConvolution_memLp f g).toLp _

private theorem cylinderConvolutionLp_ae (f : CylinderL1) (g : CylinderL2) :
    ⇑(cylinderConvolutionLp f g) =ᵐ[phaseFrequencyMeasure] cylinderConvolutionRaw f g :=
  (cylinderConvolution_memLp f g).coeFn_toLp

private theorem cylinderConvolutionLp_norm (f : CylinderL1) (g : CylinderL2) :
    ‖cylinderConvolutionLp f g‖ ≤ ‖f‖ * ‖g‖ := by
  have h := cylinderConvolutionRaw_bound (Lp.stronglyMeasurable f).measurable (Lp.stronglyMeasurable g).measurable
  rw [← Lp.enorm_toLp (cylinderConvolution_memLp f g), ← Lp.enorm_def, ← Lp.enorm_def] at h
  simpa only [ENNReal.toReal_mul, toReal_enorm, cylinderConvolutionLp] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top) h

private theorem cylinderConvolutionLp_exists_ae (f : CylinderL1) (g : CylinderL2) :
    ∀ᵐ x ∂phaseFrequencyMeasure, ConvolutionExistsAt (⇑f) (⇑g) x
      (ContinuousLinearMap.mul ℂ ℂ) phaseFrequencyMeasure :=
  cylinderConvolutionRaw_exists_ae (Lp.stronglyMeasurable f).measurable (Lp.stronglyMeasurable g).measurable
    (Lp.memLp f) (Lp.memLp g)

private theorem cylinderConvolution_add_left (f f' : CylinderL1) (g : CylinderL2) :
    cylinderConvolutionLp (f + f') g = cylinderConvolutionLp f g + cylinderConvolutionLp f' g := by
  have he : cylinderConvolutionRaw (⇑(f + f')) g = cylinderConvolutionRaw (⇑f + ⇑f') g :=
    convolution_congr _ (Lp.coeFn_add f f') EventuallyEq.rfl
  apply Lp.ext
  filter_upwards [cylinderConvolutionLp_ae (f + f') g, cylinderConvolutionLp_ae f g,
    cylinderConvolutionLp_ae f' g, Lp.coeFn_add (cylinderConvolutionLp f g) (cylinderConvolutionLp f' g),
    cylinderConvolutionLp_exists_ae f g, cylinderConvolutionLp_exists_ae f' g] with x h h₁ h₂ hadd hf hf'
  rw [h, he, hadd, Pi.add_apply, h₁, h₂]
  exact hf.add_distrib hf'

private theorem cylinderConvolution_add_right (f : CylinderL1) (g g' : CylinderL2) :
    cylinderConvolutionLp f (g + g') = cylinderConvolutionLp f g + cylinderConvolutionLp f g' := by
  have he : cylinderConvolutionRaw f (⇑(g + g')) = cylinderConvolutionRaw f (⇑g + ⇑g') :=
    convolution_congr _ EventuallyEq.rfl (Lp.coeFn_add g g')
  apply Lp.ext
  filter_upwards [cylinderConvolutionLp_ae f (g + g'), cylinderConvolutionLp_ae f g,
    cylinderConvolutionLp_ae f g', Lp.coeFn_add (cylinderConvolutionLp f g) (cylinderConvolutionLp f g'),
    cylinderConvolutionLp_exists_ae f g, cylinderConvolutionLp_exists_ae f g'] with x h h₁ h₂ hadd hg hg'
  rw [h, he, hadd, Pi.add_apply, h₁, h₂]
  exact hg.distrib_add hg'

private theorem cylinderConvolution_smul_left (c : ℂ) (f : CylinderL1) (g : CylinderL2) :
    cylinderConvolutionLp (c • f) g = c • cylinderConvolutionLp f g := by
  have he : cylinderConvolutionRaw (⇑(c • f)) g = c • cylinderConvolutionRaw f g :=
    (convolution_congr _ (Lp.coeFn_smul c f) EventuallyEq.rfl).trans smul_convolution
  apply Lp.ext
  filter_upwards [cylinderConvolutionLp_ae (c • f) g, cylinderConvolutionLp_ae f g,
    Lp.coeFn_smul c (cylinderConvolutionLp f g)] with x h h' hc
  simp only [h, he, hc, Pi.smul_apply, h']

private theorem cylinderConvolution_smul_right (c : ℂ) (f : CylinderL1) (g : CylinderL2) :
    cylinderConvolutionLp f (c • g) = c • cylinderConvolutionLp f g := by
  have he : cylinderConvolutionRaw f (⇑(c • g)) = c • cylinderConvolutionRaw f g :=
    (convolution_congr _ EventuallyEq.rfl (Lp.coeFn_smul c g)).trans convolution_smul
  apply Lp.ext
  filter_upwards [cylinderConvolutionLp_ae f (c • g), cylinderConvolutionLp_ae f g,
    Lp.coeFn_smul c (cylinderConvolutionLp f g)] with x h h' hc
  simp only [h, he, hc, Pi.smul_apply, h']

/-- Convolution by a full cylindrical L¹ density acts on cylindrical L²
with its L¹ operator bound. -/
def cylinderConvolution : CylinderL1 →L[ℂ] CylinderL2 →L[ℂ] CylinderL2 :=
  (LinearMap.mk₂ ℂ cylinderConvolutionLp cylinderConvolution_add_left cylinderConvolution_smul_left
    cylinderConvolution_add_right cylinderConvolution_smul_right).mkContinuous₂ 1
      (fun f g => by change ‖cylinderConvolutionLp f g‖ ≤ 1 * ‖f‖ * ‖g‖; rw [one_mul]; exact cylinderConvolutionLp_norm f g)

theorem cylinderConvolution_ae (f : CylinderL1) (g : CylinderL2) :
    ⇑(cylinderConvolution f g) =ᵐ[phaseFrequencyMeasure] cylinderConvolutionRaw f g :=
  cylinderConvolutionLp_ae f g

theorem cylinderConvolution_norm_le (f : CylinderL1) : ‖cylinderConvolution f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (cylinderConvolutionLp_norm f)

private def convolutionPair (f : CylinderL1) (v u : CylinderL2) (y x : PhaseFrequency) : ℂ :=
  f y * (u (x - y) * conj (v x))

private theorem convolutionPair_integrable (f : CylinderL1) (v u : CylinderL2) :
    Integrable (Function.uncurry (convolutionPair f v u)) (phaseFrequencyMeasure.prod phaseFrequencyMeasure) := by
  let g := Function.uncurry (convolutionPair f v u)
  have hf := (Lp.stronglyMeasurable f).measurable
  have hv := (Lp.stronglyMeasurable v).measurable
  have hu := (Lp.stronglyMeasurable u).measurable
  have hm : Measurable g := (hf.comp measurable_fst).mul
    ((hu.comp (measurable_snd.sub measurable_fst)).mul (Complex.continuous_conj.measurable.comp (hv.comp measurable_snd)))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hm.enorm.aemeasurable]
  have hpoint (y : PhaseFrequency) :
      (∫⁻ x, ‖g (y, x)‖ₑ ∂phaseFrequencyMeasure) ≤ ‖f y‖ₑ * (‖u‖ₑ * ‖v‖ₑ) := by
    let U (x : PhaseFrequency) := u (x - y)
    let V (x : PhaseFrequency) := conj (v x)
    have hU : Measurable U := hu.comp (measurable_id.sub measurable_const)
    have hV : Measurable V := Complex.continuous_conj.measurable.comp hv
    have hUl : eLpNorm U 2 phaseFrequencyMeasure = ‖u‖ₑ := by
      rw [Lp.enorm_def]
      simpa only [U, Function.comp_def, sub_eq_add_neg] using
        eLpNorm_comp_measurePreserving (Lp.stronglyMeasurable u).aestronglyMeasurable
          (measurePreserving_add_right phaseFrequencyMeasure (-y)) (p := 2)
    have hVl : eLpNorm V 2 phaseFrequencyMeasure = ‖v‖ₑ := by
      rw [Lp.enorm_def]
      exact eLpNorm_congr_enorm_ae hV.aestronglyMeasurable (Lp.stronglyMeasurable v).aestronglyMeasurable
        (Eventually.of_forall fun x => by simp [V, ← ofReal_norm])
    have hprod := eLpNorm_smul_le_mul_eLpNorm (μ := phaseFrequencyMeasure) (p := 2) (q := 2) (r := 1)
      hU.aestronglyMeasurable hV.aestronglyMeasurable
    change eLpNorm (U * V) 1 phaseFrequencyMeasure ≤ _ at hprod
    rw [hUl, hVl, eLpNorm_one_eq_lintegral_enorm (hU.mul hV).aestronglyMeasurable] at hprod
    change (∫⁻ x, ‖f y * (U x * V x)‖ₑ ∂phaseFrequencyMeasure) ≤ _
    calc
      _ = ∫⁻ x, ‖f y‖ₑ * ‖U x * V x‖ₑ ∂phaseFrequencyMeasure := by
        apply lintegral_congr
        intro x
        exact enorm_mul _ _
      _ = ‖f y‖ₑ * ∫⁻ x, ‖U x * V x‖ₑ ∂phaseFrequencyMeasure :=
        lintegral_const_mul _ (hU.mul hV).enorm
      _ ≤ _ := mul_le_mul_right hprod _
  refine (lintegral_mono hpoint).trans_lt ?_
  rw [lintegral_mul_const _ hf.enorm, ← eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable, ← Lp.enorm_def]
  exact ENNReal.mul_lt_top enorm_lt_top (ENNReal.mul_lt_top enorm_lt_top enorm_lt_top)

private theorem inner_cylinderConvolution (f : CylinderL1) (v u : CylinderL2) :
    ⟪v, cylinderConvolution f u⟫_ℂ = ∫ y, ∫ x, convolutionPair f v u y x ∂phaseFrequencyMeasure ∂phaseFrequencyMeasure := by
  rw [integral_integral_swap (convolutionPair_integrable f v u), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cylinderConvolution_ae f u] with x hx
  simp only [RCLike.inner_apply, hx, show RCLike.conj = starRingEnd ℂ from rfl]
  change (∫ y, f y * u (x - y) ∂phaseFrequencyMeasure) * conj (v x) = _
  rw [← integral_mul_const]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => by simp only [convolutionPair, mul_assoc]

/-- A conjugate-symmetric Fourier coefficient defines a self-adjoint
multiplication operator on cylindrical L². -/
theorem cylinderConvolution_inner (f : CylinderL1)
    (hf : (fun p => f (-p)) =ᵐ[phaseFrequencyMeasure] fun p => conj (f p)) (v u : CylinderL2) :
    ⟪cylinderConvolution f v, u⟫_ℂ = ⟪v, cylinderConvolution f u⟫_ℂ := by
  rw [← inner_conj_symm (𝕜 := ℂ) (cylinderConvolution f v) u,
    inner_cylinderConvolution, inner_cylinderConvolution]
  change conj (∫ y, ∫ x, convolutionPair f u v y x ∂phaseFrequencyMeasure ∂phaseFrequencyMeasure) = _
  simp only [← integral_conj]
  symm
  calc
    _ = ∫ y, ∫ x, f y * (u x * conj (v (x + y))) ∂phaseFrequencyMeasure ∂phaseFrequencyMeasure := by
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      have he := integral_add_right_eq_self (μ := phaseFrequencyMeasure) (convolutionPair f v u y) y
      simpa only [convolutionPair, add_sub_cancel_right] using he.symm
    _ = ∫ y, ∫ x, f (-y) * (u x * conj (v (x - y))) ∂phaseFrequencyMeasure ∂phaseFrequencyMeasure := by
      simpa only [sub_eq_add_neg] using (integral_neg_eq_self
        (fun y => ∫ x, f y * (u x * conj (v (x + y))) ∂phaseFrequencyMeasure) phaseFrequencyMeasure).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hf] with y hy
      rw [hy]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      simp only [convolutionPair, map_mul, Complex.conj_conj]
      ring

/-- The unbounded physical spatial derivative symbol, before any cutoff. -/
def cylinderDerivativeDensity (Q : ℝ) (i : Axis) (f : PhaseFrequency → ℂ) : PhaseFrequency → ℂ :=
  fun p => auxModeMultiplier Q i p.1 p.2 * f p

theorem cylinderDerivativeDensity_measurable (Q : ℝ) (i : Axis)
    {f : PhaseFrequency → ℂ} (hf : Measurable f) :
    Measurable (cylinderDerivativeDensity Q i f) := by
  apply measurable_from_prod_countable_right
  intro l
  exact phaseModeDerivative_measurable Q i (fun l => hf.comp (measurable_const.prodMk measurable_id)) l

/-- The exact Leibniz rule on the full cylindrical frequency space.
Its multiplier includes the same angular term as the bounded cutoff derivative. -/
theorem cylinderConvolution_derivative_ae (Q : ℝ) (i : Axis) {f g : PhaseFrequency → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    (hfp : MemLp f 1 phaseFrequencyMeasure) (hgp : MemLp g 2 phaseFrequencyMeasure)
    (hdf : MemLp (cylinderDerivativeDensity Q i f) 1 phaseFrequencyMeasure)
    (hdg : MemLp (cylinderDerivativeDensity Q i g) 2 phaseFrequencyMeasure) :
    cylinderDerivativeDensity Q i (cylinderConvolutionRaw f g) =ᵐ[phaseFrequencyMeasure]
      cylinderConvolutionRaw (cylinderDerivativeDensity Q i f) g +
        cylinderConvolutionRaw f (cylinderDerivativeDensity Q i g) := by
  have hdF := cylinderDerivativeDensity_measurable Q i hf
  have hdG := cylinderDerivativeDensity_measurable Q i hg
  filter_upwards [cylinderConvolutionRaw_exists_ae hdF hg hdf hgp,
    cylinderConvolutionRaw_exists_ae hf hdG hfp hdg] with p hF hG
  change auxModeMultiplier Q i p.1 p.2 * (∫ x, f x * g (p - x) ∂phaseFrequencyMeasure) =
    (∫ x, cylinderDerivativeDensity Q i f x * g (p - x) ∂phaseFrequencyMeasure) +
      ∫ x, f x * cylinderDerivativeDensity Q i g (p - x) ∂phaseFrequencyMeasure
  change Integrable (fun x => cylinderDerivativeDensity Q i f x * g (p - x)) phaseFrequencyMeasure at hF
  change Integrable (fun x => f x * cylinderDerivativeDensity Q i g (p - x)) phaseFrequencyMeasure at hG
  rw [← integral_const_mul, ← integral_add hF hG]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have hsym : auxModeMultiplier Q i p.1 p.2 =
      auxModeMultiplier Q i x.1 x.2 + auxModeMultiplier Q i (p - x).1 (p - x).2 := by
    have h := auxModeMultiplier_add Q i x.1 (p - x).1 x.2 (p - x).2
    change auxModeMultiplier Q i (x + (p - x)).1 (x + (p - x)).2 = _ at h
    simpa only [show x + (p - x) = p by abel] using h
  simp only [cylinderDerivativeDensity, hsym]
  ring

/-- The differentiated-coefficient term controls the commutator with a
bound independent of the cutoff and with no derivative on the input. -/
theorem cylinderConvolution_commutator_bound (Q : ℝ) (i : Axis) {f g : PhaseFrequency → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    (hfp : MemLp f 1 phaseFrequencyMeasure) (hgp : MemLp g 2 phaseFrequencyMeasure)
    (hdf : MemLp (cylinderDerivativeDensity Q i f) 1 phaseFrequencyMeasure)
    (hdg : MemLp (cylinderDerivativeDensity Q i g) 2 phaseFrequencyMeasure) :
    eLpNorm (cylinderDerivativeDensity Q i (cylinderConvolutionRaw f g) -
      cylinderConvolutionRaw f (cylinderDerivativeDensity Q i g)) 2 phaseFrequencyMeasure ≤
        eLpNorm (cylinderDerivativeDensity Q i f) 1 phaseFrequencyMeasure * eLpNorm g 2 phaseFrequencyMeasure := by
  have h : (cylinderDerivativeDensity Q i (cylinderConvolutionRaw f g) -
      cylinderConvolutionRaw f (cylinderDerivativeDensity Q i g)) =ᵐ[phaseFrequencyMeasure]
      cylinderConvolutionRaw (cylinderDerivativeDensity Q i f) g := by
    filter_upwards [cylinderConvolution_derivative_ae Q i hf hg hfp hgp hdf hdg] with p hp
    change cylinderDerivativeDensity Q i (cylinderConvolutionRaw f g) p -
      cylinderConvolutionRaw f (cylinderDerivativeDensity Q i g) p = _
    rw [hp, Pi.add_apply, add_sub_cancel_right]
  rw [eLpNorm_congr_ae h]
  exact cylinderConvolutionRaw_bound (cylinderDerivativeDensity_measurable Q i hf) hg

/-- A projected input has its usual physical derivative in L², namely
the bounded modulated derivative on the same cutoff. -/
theorem cylinderCutDerivative_ae_uncut (Q : ℝ) (n : ℕ) (i : Axis) (v : CylinderL2) :
    ⇑(cylinderCutDerivative Q n i (cylinderCut n v)) =ᵐ[phaseFrequencyMeasure]
      cylinderDerivativeDensity Q i (cylinderCut n v) := by
  filter_upwards [cylinderCutDerivative_ae Q n i (cylinderCut n v), cylinderCut_ae n v] with p hp hv
  by_cases h : p ∈ cylinderCutSet n
  · rw [hp, indicator_of_mem h]
    rfl
  · rw [hp, indicator_of_notMem h]
    change 0 = auxModeMultiplier Q i p.1 p.2 * cylinderCut n v p
    rw [hv, indicator_of_notMem h, mul_zero]

/-- On the two sides of the same cutoff, the commutator is exactly
the convolution by the differentiated coefficient, with a minus sign. -/
theorem cylinderCut_convolution_commutator (Q : ℝ) (n : ℕ) (i : Axis)
    (f df : CylinderL1) (hdf : ⇑df =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i f)
    (u : CylinderL2) :
    cylinderCut n
      (cylinderConvolution f (cylinderCutDerivative Q n i (cylinderCut n u)) -
        cylinderCutDerivative Q n i (cylinderConvolution f (cylinderCut n u))) =
      -cylinderCut n (cylinderConvolution df (cylinderCut n u)) := by
  let v := cylinderCut n u
  let D := cylinderCutDerivative Q n i
  let A := cylinderConvolution f
  let A' := cylinderConvolution df
  have hdv : ⇑(D v) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i v :=
    cylinderCutDerivative_ae_uncut Q n i u
  have hLeibniz := cylinderConvolution_derivative_ae Q i (Lp.stronglyMeasurable f).measurable
    (Lp.stronglyMeasurable v).measurable (Lp.memLp f) (Lp.memLp v) ((Lp.memLp df).ae_eq hdf)
    ((Lp.memLp (D v)).ae_eq hdv)
  have hA : ⇑(A (D v)) =ᵐ[phaseFrequencyMeasure] cylinderConvolutionRaw f (cylinderDerivativeDensity Q i v) :=
    (cylinderConvolution_ae f (D v)).trans
      (EventuallyEq.of_eq (convolution_congr _ EventuallyEq.rfl hdv))
  have hA' : ⇑(A' v) =ᵐ[phaseFrequencyMeasure] cylinderConvolutionRaw (cylinderDerivativeDensity Q i f) v :=
    (cylinderConvolution_ae df v).trans
      (EventuallyEq.of_eq (convolution_congr _ hdf EventuallyEq.rfl))
  change cylinderCut n (A (D v) - D (A v)) = -cylinderCut n (A' v)
  apply Lp.ext
  filter_upwards [cylinderCut_ae n (A (D v) - D (A v)), cylinderCut_ae n (A' v),
    Lp.coeFn_sub (A (D v)) (D (A v)), Lp.coeFn_neg (cylinderCut n (A' v)),
    cylinderCutDerivative_ae Q n i (A v), cylinderConvolution_ae f v,
    hA, hA', hLeibniz] with p hL hR hs hn hD hAv h₁ h₂ h₃
  rw [hL, hn, Pi.neg_apply, hR]
  by_cases h : p ∈ cylinderCutSet n
  · rw [indicator_of_mem h, indicator_of_mem h, hs, Pi.sub_apply, h₁, h₂]
    change _ - D (A v) p = _
    change (D (A v)) p = _ at hD
    rw [hD, indicator_of_mem h, hAv]
    change _ - cylinderDerivativeDensity Q i (cylinderConvolutionRaw f v) p = _
    rw [h₃, Pi.add_apply]
    ring
  · simp only [indicator_of_notMem h, neg_zero]

/-- The cutoff-sandwiched symmetric convolution principal term is
controlled by the full L¹ norm of the derivative of its coefficient. -/
theorem cylinderConvolution_principal_energy (Q : ℝ) (n : ℕ) (i : Axis)
    (f df : CylinderL1) (hdf : ⇑df =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i f)
    (hA : ∀ v w, ⟪cylinderConvolution f v, w⟫_ℂ = ⟪v, cylinderConvolution f w⟫_ℂ)
    (u : CylinderL2) :
    |2 * (⟪u, cylinderCut n (cylinderConvolution f
      (cylinderCutDerivative Q n i (cylinderCut n u)))⟫_ℂ).re| ≤ ‖df‖ * ‖u‖ ^ 2 := by
  let P := cylinderCut n
  let D := cylinderCutDerivative Q n i
  let A := cylinderConvolution f
  let A' := cylinderConvolution df
  let W := A (D (P u)) - D (A (P u))
  have hc : P W = -P (A' (P u)) := cylinderCut_convolution_commutator Q n i f df hdf u
  change |2 * (⟪u, P (A (D (P u)))⟫_ℂ).re| ≤ _
  rw [sandwich_principal_energy P A D (cylinderCut_inner n) hA (cylinderCutDerivative_skew Q n i)]
  change |(⟪P u, W⟫_ℂ).re| ≤ _
  rw [cylinderCut_inner n u W, hc, inner_neg_right, Complex.neg_re, abs_neg]
  have hP (x : CylinderL2) : ‖P x‖ ≤ ‖x‖ :=
    (P.le_opNorm x).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (cylinderCut_norm n) (norm_nonneg x))
  calc
    _ ≤ ‖⟪u, P (A' (P u))⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖u‖ * ‖P (A' (P u))‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖df‖ * ‖u‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg u)
      exact (hP _).trans ((cylinderConvolutionLp_norm df (P u)).trans
        (mul_le_mul_of_nonneg_left (hP u) (norm_nonneg df)))
    _ = _ := by ring

end QG.Scalar.Geometry.AuxiliaryPrice
