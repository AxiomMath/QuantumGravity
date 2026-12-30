import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPhaseRegularity
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierInversion
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Uniqueness of absolutely summable cylindrical inverse Fourier densities. -/

noncomputable section
open AddCircle Filter MeasureTheory
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap ComplexConjugate

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

private abbrev period : ℝ := 2 * Real.pi

local instance : Fact (0 < period) := ⟨by unfold period; positivity⟩

private theorem phaseCharacter (l : ℤ) (a : ℝ) :
    @fourier period l (a : AddCircle period) = cis ((l : ℝ) * a) := by
  rw [fourier_coe_apply, cis]
  congr 1
  push_cast
  change 2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) * (a : ℂ) / (2 * (Real.pi : ℂ)) = _
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private theorem phaseCoefficient (a : ℤ → ℂ) (ha : Summable (fun l => ‖a l‖)) (j : ℤ) :
    fourierCoeff (T := period) (fun t => ∑' l, a l * fourier l t) j = a j := by
  let F (l : ℤ) (t : AddCircle period) := fourier (-j) t * (a l * fourier l t)
  have hNorm (l : ℤ) (t : AddCircle period) : ‖F l t‖ = ‖a l‖ := by
    simp only [F, norm_mul]
    rw [show ‖fourier (-j) t‖ = 1 from Circle.norm_coe _, show ‖fourier l t‖ = 1 from Circle.norm_coe _,
      mul_one, one_mul]
  have hInt (l : ℤ) : Integrable (F l) haarAddCircle :=
    (integrable_const ‖a l‖).mono'
      (((fourier (-j) : C(AddCircle period, ℂ)).continuous.mul
        (continuous_const.mul (fourier l).continuous)).aestronglyMeasurable)
      (.of_forall fun t => by rw [hNorm])
  have hSum : Summable (fun l => ∫ t, ‖F l t‖ ∂haarAddCircle) := by
    simp_rw [hNorm, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    exact ha
  unfold fourierCoeff
  simp only [smul_eq_mul, ← tsum_mul_left]
  change (∫ t, ∑' l, F l t ∂haarAddCircle) = _
  rw [← integral_tsum_of_summable_integral_norm hInt hSum]
  have hTerm (l : ℤ) : (∫ t, F l t ∂haarAddCircle) = a l * (Pi.single l 1 : ℤ → ℂ) j := by
    change fourierCoeff (fun t : AddCircle period => a l * fourier l t) j = _
    rw [fourierCoeff.const_mul, fourierCoeff_fourier]
  simp_rw [hTerm, Pi.single_apply]
  rw [tsum_eq_single j]
  · simp
  · intro l hl
    simp [Ne.symm hl]

private def spatialCoefficient (f : ModeDensity) (x : Space3) (l : ℤ) : ℂ :=
  ∫ k, cis ⟪k, x⟫_ℝ * f l k

private theorem spatialCoefficient_summable {f : ModeDensity} {s : ℕ}
    (hf : ∀ l, Measurable (f l)) (hn : modeSourceNorm s 1 f < ∞) (x : Space3) :
    Summable (fun l => ‖spatialCoefficient f x l‖) := by
  obtain ⟨_, hSum⟩ := modeSourceNorm_L1_integrable (fun l => (hf l).aestronglyMeasurable) hn
  refine hSum.of_nonneg_of_le (fun _ => norm_nonneg _) fun l => ?_
  unfold spatialCoefficient
  exact (norm_integral_le_integral_norm _).trans (by
    simp only [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul, le_refl])

private theorem evalMode_unshift (Q a : ℝ) (f : ModeDensity) (x : Space3) :
    evalMode Q f (a - Q * x 2) x =
      (auxFourierNormalization : ℂ) *
        ∑' l, spatialCoefficient f x l * fourier l (a : AddCircle period) := by
  unfold evalMode
  congr 1
  apply tsum_congr
  intro l
  rw [phaseCharacter, spatialCoefficient, ← integral_mul_const]
  apply integral_congr_ae
  refine .of_forall fun k => ?_
  simp only [sub_add_cancel, cis, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

private theorem cis_integral_injective {f g : Space3 → ℂ}
    (hf : Integrable f) (hg : Integrable g)
    (h : ∀ x : Space3, ∫ k, cis ⟪k, x⟫_ℝ * f k = ∫ k, cis ⟪k, x⟫_ℝ * g k) :
    f =ᵐ[volume] g := by
  apply ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable hg.locallyIntegrable
  intro b hb hbSupp
  let B : SchwartzMap Space3 ℂ := (hbSupp.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hb)
  let D : SchwartzMap Space3 ℂ := 𝓕⁻ B
  have hFourier : 𝓕 f = 𝓕 g := by
    funext x
    rw [Real.fourier_eq', Real.fourier_eq']
    have hp (k : Space3) :
        Complex.exp (↑(-2 * Real.pi * ⟪k, x⟫_ℝ) * Complex.I) = cis ⟪k, (-period) • x⟫_ℝ := by
      rw [real_inner_smul_right, cis]
      congr 1
      push_cast
      ring
    simpa only [hp, smul_eq_mul] using h ((-period) • x)
  have hs (v : Space3 → ℂ) (hv : Integrable v) :
      (∫ x, (𝓕 v) x * D x) = ∫ x, v x * B x := by
    have H := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (μ := (volume : Measure Space3)) (ν := (volume : Measure Space3))
      (e := Real.fourierChar) (L := innerₗ Space3) Real.continuous_fourierChar continuous_inner
      hv D.integrable
    have hflip : (innerₗ Space3).flip = innerₗ Space3 := by
      ext k x : 2
      change ⟪x, k⟫_ℝ = ⟪k, x⟫_ℝ
      exact real_inner_comm k x
    have hD : 𝓕 D = B := FourierTransform.fourier_fourierInv_eq B
    rw [hflip] at H
    change (∫ x, (𝓕 v) x • D x) = ∫ x, v x • (𝓕 (D : Space3 → ℂ)) x at H
    rw [← SchwartzMap.fourier_coe, hD] at H
    simpa only [smul_eq_mul] using H
  have he : (∫ x, f x * B x) = ∫ x, g x * B x := by
    rw [← hs f hf, hFourier, hs g hg]
  simp_rw [Complex.real_smul]
  change (∫ x, B x * f x) = ∫ x, B x * g x
  simpa only [mul_comm] using he

/-- Equality of the inverse traces at every phase and spatial point
identifies the Fourier densities almost everywhere in each mode. -/
theorem evalMode_injective_ae {f g : ModeDensity} {s t : ℕ} (Q : ℝ)
    (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l))
    (hfn : modeSourceNorm s 1 f < ∞) (hgn : modeSourceNorm t 1 g < ∞)
    (h : ∀ a x, evalMode Q f a x = evalMode Q g a x) :
    ∀ l, f l =ᵐ[volume] g l := by
  have hcoeff (x : Space3) (l : ℤ) :
      spatialCoefficient f x l = spatialCoefficient g x l := by
    have he : (fun t : AddCircle period => ∑' l, spatialCoefficient f x l * fourier l t) =
        fun t => ∑' l, spatialCoefficient g x l * fourier l t := by
      funext t
      induction t using QuotientAddGroup.induction_on with
      | _ a =>
        have he := h (a - Q * x 2) x
        rw [evalMode_unshift, evalMode_unshift] at he
        exact mul_left_cancel₀
          (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (Fact.out : 0 < period) _).ne') he
    rw [← phaseCoefficient _ (spatialCoefficient_summable hf hfn x) l, he,
      phaseCoefficient _ (spatialCoefficient_summable hg hgn x) l]
  obtain ⟨hfI, _⟩ := modeSourceNorm_L1_integrable (fun l => (hf l).aestronglyMeasurable) hfn
  obtain ⟨hgI, _⟩ := modeSourceNorm_L1_integrable (fun l => (hg l).aestronglyMeasurable) hgn
  exact fun l => cis_integral_injective (hfI l) (hgI l) (fun x => hcoeff x l)

private def reflectedMode (f : ModeDensity) : ModeDensity := fun l k => star (f (-l) (-k))

private theorem reflectedMode_norm {f : ModeDensity} (hf : ∀ l, Measurable (f l))
    (s : ℕ) : modeSourceNorm s 1 (reflectedMode f) = modeSourceNorm s 1 f := by
  unfold modeSourceNorm
  rw [← (Equiv.neg ℤ).tsum_eq (fun l => eLpNorm (weightedMode s f l) 1 volume)]
  apply tsum_congr
  intro l
  rw [Equiv.neg_apply, ← eLpNorm_comp_measurePreserving
    (weightedMode_measurable (hf (-l)).aestronglyMeasurable)
    (Measure.measurePreserving_neg (volume : Measure Space3))]
  refine eLpNorm_congr_norm_ae (weightedMode_measurable
    (Complex.continuous_conj.measurable.comp ((hf (-l)).comp measurable_neg)).aestronglyMeasurable)
    ((weightedMode_measurable (hf (-l)).aestronglyMeasurable).comp_measurePreserving
      (Measure.measurePreserving_neg (volume : Measure Space3))) ?_
  refine .of_forall fun k => ?_
  simp only [norm_weightedMode, reflectedMode, norm_star, Function.comp_apply]
  congr 1
  simp [auxModeWeight, bracket]

private theorem evalMode_reflectedMode (Q t : ℝ) (f : ModeDensity) (x : Space3) :
    evalMode Q (reflectedMode f) t x = star (evalMode Q f t x) := by
  unfold evalMode
  rw [star_mul', show star (auxFourierNormalization : ℂ) = (auxFourierNormalization : ℂ)
    from Complex.conj_ofReal _, tsum_star, ← (Equiv.neg ℤ).tsum_eq
    (fun l => star (auxFourierMode Q f t x l))]
  congr 1
  apply tsum_congr
  intro l
  simp only [Equiv.neg_apply, auxFourierMode, Complex.star_def, ← integral_conj]
  conv_lhs => rw [← integral_neg_eq_self (μ := (volume : Measure Space3))]
  apply integral_congr_ae
  refine .of_forall fun k => ?_
  simp only [reflectedMode, neg_neg, Complex.star_def, map_mul, ← Complex.exp_conj,
    cis, Int.cast_neg, neg_mul, inner_neg_left]
  congr 2
  simp
  ring

/-- A real physical trace determines a conjugate-symmetric Fourier density. -/
theorem modeConjugateSymmetric_of_real_evalMode {f : ModeDensity} {s : ℕ} (Q : ℝ)
    (hf : ∀ l, Measurable (f l)) (hfn : modeSourceNorm s 1 f < ∞)
    (h : ∀ a x, star (evalMode Q f a x) = evalMode Q f a x) : ModeConjugateSymmetric f := by
  have hr (l : ℤ) : Measurable (reflectedMode f l) :=
    Complex.continuous_conj.measurable.comp ((hf (-l)).comp measurable_neg)
  have he := evalMode_injective_ae Q hf hr hfn ((reflectedMode_norm hf s).trans_lt hfn)
    (fun a x => (h a x).symm.trans (evalMode_reflectedMode Q a f x).symm)
  intro l
  filter_upwards [he l] with k hk
  simpa only [reflectedMode, star_star] using (congrArg star hk).symm

end QG.Scalar.Geometry.AuxiliaryPrice
