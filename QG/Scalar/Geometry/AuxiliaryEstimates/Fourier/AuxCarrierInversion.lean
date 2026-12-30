import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierHarmonic
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxProductReconstruct
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.Inversion

/-! Fourier inversion of a periodic spatial profile, with the normalization of
the canonical mode reconstruction. -/

noncomputable section
open Filter MeasureTheory
open scoped FourierTransform InnerProductSpace ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

private abbrev period : ℝ := 2 * Real.pi

local instance : Fact (0 < period) := ⟨by unfold period; positivity⟩

private abbrev periodMeasure : Measure ℝ := volume.restrict (Set.Ioc 0 period)

private def timeCoefficient (f : Periodic) (l : ℤ) (x : Space3) : ℂ :=
  (∫ a, cis (-(l : ℝ) * a) * (f a x : ℂ) ∂periodMeasure) / (period : ℂ)

private theorem circleFourier (l : ℤ) (a : ℝ) :
    @fourier period l (a : AddCircle period) = cis ((l : ℝ) * a) := by
  rw [fourier_coe_apply, cis]
  congr 1
  push_cast
  change 2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) * (a : ℂ) / (2 * (Real.pi : ℂ)) = _
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private theorem periodicPoint (f : Periodic)
    (hf : Continuous (Function.uncurry f)) (hp : Function.Periodic f period)
    (x : Space3) : ∃ F : C(AddCircle period, ℂ),
      (∀ a : ℝ, F (a : AddCircle period) = (f a x : ℂ)) ∧
      ∀ l, fourierCoeff F l = timeCoefficient f l x := by
  have h : Function.Periodic (fun a => (f a x : ℂ)) period :=
    fun a => congrArg (fun v : Space3 → ℝ => (v x : ℂ)) (hp a)
  have hLift : Continuous h.lift := by
    rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples period)).continuous_iff]
    have he : h.lift ∘ QuotientAddGroup.mk = fun a => (f a x : ℂ) :=
      funext h.lift_coe
    rw [he]
    exact Complex.continuous_ofReal.comp (hf.comp (continuous_id.prodMk continuous_const))
  let F : C(AddCircle period, ℂ) := ⟨h.lift, hLift⟩
  refine ⟨F, h.lift_coe, fun l => ?_⟩
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, intervalIntegral.integral_of_le
    (show 0 ≤ period by positivity)]
  unfold timeCoefficient
  simp only [circleFourier, Int.cast_neg, smul_eq_mul, Complex.real_smul, one_div]
  simp_rw [show ∀ a : ℝ, F (a : AddCircle period) = (f a x : ℂ) from h.lift_coe]
  rw [div_eq_inv_mul, Complex.ofReal_inv]

private theorem harmonic_spatialFourier (f : Periodic)
    (hf : Continuous (Function.uncurry f)) (hg : Integrable (Function.uncurry f)
      (periodMeasure.prod volume)) (l : ℤ) (k : Space3) :
    harmonic f l k = (auxFourierNormalization : ℂ) *
      (𝓕 (timeCoefficient f l)) (period⁻¹ • k) := by
  have hK : ∀ x : Space3, ‖cis (-⟪k,x⟫_ℝ)‖ = 1 :=
    fun x => Complex.norm_exp_I_mul_ofReal _
  have hL : ∀ a : ℝ, ‖cis (-(l : ℝ) * a)‖ = 1 :=
    fun a => Complex.norm_exp_I_mul_ofReal _
  have hI : Integrable (fun p : ℝ × Space3 =>
      cis (-(l : ℝ) * p.1) * (cis (-⟪k,p.2⟫_ℝ) * (f p.1 p.2 : ℂ)))
        (periodMeasure.prod volume) := by
    apply hg.norm.mono'
    · exact (show Continuous (fun p : ℝ × Space3 =>
        cis (-(l : ℝ) * p.1) * (cis (-⟪k,p.2⟫_ℝ) * (f p.1 p.2 : ℂ))) by
          unfold cis
          fun_prop).aestronglyMeasurable
    · exact .of_forall fun p => by simp only [norm_mul, hK, hL, one_mul, Complex.norm_real]; rfl
  have hPhase (x : Space3) :
      (Real.fourierChar (-⟪x, period⁻¹ • k⟫_ℝ) : ℂ) = cis (-⟪k,x⟫_ℝ) := by
    rw [Real.fourierChar_apply, cis, real_inner_smul_right, real_inner_comm x k]
    congr 1
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [ScalarModel.harmonic, intervalIntegral.integral_of_le (show 0 ≤ period by positivity),
    Real.fourier_eq]
  simp only [Circle.smul_def, smul_eq_mul, hPhase, timeCoefficient]
  unfold transform
  have he (a : ℝ) : cis (-(l : ℝ) * a) * ((auxFourierNormalization : ℂ) *
      ∫ x, Complex.exp (-Complex.I * ↑⟪k,x⟫_ℝ) * (f a x : ℂ)) =
      (auxFourierNormalization : ℂ) *
        ∫ x, cis (-(l : ℝ) * a) * (cis (-⟪k,x⟫_ℝ) * (f a x : ℂ)) := by
    rw [integral_const_mul, mul_left_comm]
    simp only [cis, Complex.ofReal_neg, mul_neg, neg_mul]
  change ((∫ a, cis (-(l : ℝ) * a) * ((auxFourierNormalization : ℂ) *
    ∫ x, Complex.exp (-Complex.I * ↑⟪k,x⟫_ℝ) * (f a x : ℂ)) ∂periodMeasure) / (period : ℂ)) = _
  simp_rw [he]
  rw [integral_const_mul, integral_integral_swap hI, div_eq_mul_inv, mul_assoc, ← integral_mul_const]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  have hSwap (a : ℝ) : cis (-(l : ℝ) * a) * (cis (-⟪k,x⟫_ℝ) * (f a x : ℂ)) =
      cis (-⟪k,x⟫_ℝ) * (cis (-(l : ℝ) * a) * (f a x : ℂ)) := mul_left_comm _ _ _
  simp_rw [hSwap, integral_const_mul, div_eq_mul_inv, mul_assoc]

theorem spatial_inversion {f : Space3 → ℂ} {b : Space3 → ℂ}
    (hf : Continuous f) (hfI : Integrable f) (hbI : Integrable b)
    (h : ∀ k, b k = (auxFourierNormalization : ℂ) * (𝓕 f) (period⁻¹ • k))
    (x : Space3) :
    (auxFourierNormalization : ℂ) * (∫ k, cis ⟪k,x⟫_ℝ * b k) = f x := by
  let d := auxFourierNormalization
  have ha : 0 < period := Fact.out
  have hd : 0 < d := Real.rpow_pos_of_pos ha _
  have hJac : d ^ 2 * period ^ 3 = 1 := by
    change (period ^ (-3 / 2 : ℝ)) ^ 2 * period ^ 3 = 1
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha.le, ← Real.rpow_natCast _ 3,
      ← Real.rpow_add ha]
    norm_num
  have hF : Integrable (𝓕 f) := by
    have hb : Integrable (fun k : Space3 => (𝓕 f) (period⁻¹ • k)) := by
      convert hbI.const_mul ((d : ℂ)⁻¹) using 1
      funext k
      rw [h, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hd.ne'), one_mul]
    exact (integrable_comp_smul_iff volume (𝓕 f) (inv_ne_zero ha.ne')).mp hb
  let G : Space3 → ℂ := fun p => cis (period * ⟪p,x⟫_ℝ) * (𝓕 f) p
  have hterm (k : Space3) : cis ⟪k,x⟫_ℝ * b k = (d : ℂ) * G (period⁻¹ • k) := by
    rw [h]
    change cis ⟪k,x⟫_ℝ * ((d : ℂ) * (𝓕 f) (period⁻¹ • k)) =
      (d : ℂ) * (cis (period * ⟪period⁻¹ • k,x⟫_ℝ) * (𝓕 f) (period⁻¹ • k))
    rw [real_inner_smul_left, ← mul_assoc period, mul_inv_cancel₀ ha.ne', one_mul, mul_left_comm]
  have hInv : (∫ k, G k) = f x := by
    calc
      _ = (𝓕⁻ (𝓕 f)) x := by
        rw [Real.fourierInv_eq']
        apply integral_congr_ae
        exact .of_forall fun k => by simp only [G, period, cis, smul_eq_mul, mul_comm Complex.I]
      _ = _ := hfI.fourierInv_fourier_eq hF hf.continuousAt
  simp_rw [hterm]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume G ha.le,
    finrank_euclideanSpace_fin, hInv, Complex.real_smul]
  change (d : ℂ) * ((d : ℂ) * ((period ^ 3 : ℝ) * f x)) = _
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← pow_two,
    ← Complex.ofReal_mul, hJac, Complex.ofReal_one, one_mul]

private theorem timeCoefficient_continuous (f : Periodic) (hf : Continuous (Function.uncurry f))
    {M : ℝ} (hb : ∀ a x, |f a x| ≤ M) (l : ℤ) :
    Continuous (timeCoefficient f l) := by
  unfold timeCoefficient
  apply Continuous.div_const
  refine continuous_of_dominated (bound := fun _ => M) (fun x => ?_) (fun x => ?_)
    (integrable_const _) (.of_forall fun a => ?_)
  · exact (show Continuous (fun a => cis (-(l : ℝ) * a) * (f a x : ℂ)) by
      unfold cis
      have hc := hf.comp (continuous_id.prodMk (continuous_const (y := x)))
      fun_prop).aestronglyMeasurable
  · exact .of_forall fun a => by
      simp only [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real]
      exact hb a x
  · exact continuous_const.mul (Complex.continuous_ofReal.comp
      (hf.comp (continuous_const.prodMk continuous_id)))

private theorem timeCoefficient_integrable {f : Periodic} (hf : Continuous (Function.uncurry f))
    (hg : Integrable (Function.uncurry f) (periodMeasure.prod volume)) (l : ℤ) :
    Integrable (timeCoefficient f l) := by
  have hI : Integrable (fun p : ℝ × Space3 => cis (-(l : ℝ) * p.1) * (f p.1 p.2 : ℂ))
      (periodMeasure.prod volume) := by
    apply hg.norm.mono'
    · exact (show Continuous (fun p : ℝ × Space3 => cis (-(l : ℝ) * p.1) * (f p.1 p.2 : ℂ)) by
        unfold cis
        fun_prop).aestronglyMeasurable
    · exact .of_forall fun p => by
        simp only [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real]
        rfl
  exact hI.integral_prod_right.div_const _

/-- Inverse reconstruction on the physical slice is pointwise, including
every phase offset, whenever the harmonic norm is finite. -/
theorem evalMode_carrier_harmonic {s : ℕ} {f : Periodic}
    (hf : Continuous (Function.uncurry f)) (hp : Function.Periodic f period)
    (hI : Integrable (Function.uncurry f) (periodMeasure.prod volume))
    {M : ℝ} (hb : ∀ a x, |f a x| ≤ M)
    (hm : modeSourceNorm s 1 (harmonic f) < ∞) (Q t : ℝ) (x : Space3) :
    evalMode Q (harmonic f) t x = (alongCarrier Q t f x : ℂ) := by
  obtain ⟨hInt, hSum⟩ := modeSourceNorm_L1_integrable
    (fun l => (carrier_harmonic_measurable hf l).aestronglyMeasurable) hm
  have hSpatial (l : ℤ) := spatial_inversion (timeCoefficient_continuous f hf hb l)
    (timeCoefficient_integrable hf hI l) (hInt l) (harmonic_spatialFourier f hf hI l) x
  obtain ⟨F, hF, hCoeff⟩ := periodicPoint f hf hp x
  have hSummable : Summable (fourierCoeff F) := by
    apply Summable.of_norm
    simp_rw [hCoeff, ← hSpatial, norm_mul]
    apply (hSum.mul_left ‖(auxFourierNormalization : ℂ)‖).of_nonneg_of_le
    · exact fun _ => by positivity
    · intro l
      refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (norm_nonneg _)
      simp only [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul, le_refl]
  let a := t + Q * x 2
  have hFourier := (has_pointwise_sum_fourier_series_of_summable hSummable
    (a : AddCircle period)).tsum_eq
  change _ = (f a x : ℂ)
  rw [← hF a, ← hFourier]
  unfold evalMode
  rw [← tsum_mul_left]
  refine tsum_congr fun l => ?_
  simp only [hCoeff, circleFourier, smul_eq_mul, auxFourierMode]
  change (auxFourierNormalization : ℂ) *
    (∫ k, cis ((l : ℝ) * a + ⟪k,x⟫_ℝ) * harmonic f l k) = _
  have he (k : Space3) : cis ((l : ℝ) * a + ⟪k,x⟫_ℝ) * harmonic f l k =
      cis ((l : ℝ) * a) * (cis ⟪k,x⟫_ℝ * harmonic f l k) := by
    rw [cis, Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]
    rfl
  simp_rw [he, integral_const_mul]
  rw [mul_left_comm (auxFourierNormalization : ℂ), hSpatial, mul_comm]

end QG.Scalar.Geometry.AuxiliaryPrice
