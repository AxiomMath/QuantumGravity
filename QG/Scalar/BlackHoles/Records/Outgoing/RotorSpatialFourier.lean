import QG.Geometry.Constraints.SignMultiplier
import QG.ScalarModel.Amplitudes
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The unitary radian-normalized inverse transform for Hilbert-valued
sections of the laboratory rotor. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace QG.Scalar.Records

open ScalarModel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private theorem integral_inverse_test {f : Space3 → V} (hf : Integrable f)
    (φ : 𝓢(Space3, ℂ)) :
    (∫ x, φ x • 𝓕⁻ f x) = ∫ ξ, (𝓕⁻ φ) ξ • f ξ := by
  have hcont : Continuous (fun z : Space3 × Space3 => ((-innerₗ Space3) z.1) z.2) := by
    change Continuous (fun z : Space3 × Space3 => -⟪z.1, z.2⟫_ℝ)
    fun_prop
  have hflip : (-innerₗ Space3).flip = -innerₗ Space3 := by
    ext x y
    exact congrArg Neg.neg (real_inner_comm x y)
  have hs := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := volume) (ν := volume) Real.continuous_fourierChar hcont φ.integrable hf
  rw [hflip] at hs
  change (∫ ξ, 𝓕⁻ (⇑φ) ξ • f ξ) = ∫ x, φ x • 𝓕⁻ f x at hs
  simpa only [SchwartzMap.fourierInv_coe] using hs.symm

/-- The inverse transform of a Hilbert-valued L¹ and L² function is
represented by the ordinary Bochner Fourier integral. -/
theorem hilbert_fourierInv_ae_eq_Lp {f : Space3 → V} (hf : Integrable f)
    (hf₂ : MemLp f 2 volume) :
    (𝓕⁻ f) =ᵐ[volume] ((𝓕⁻ (hf₂.toLp f) : Lp V 2 (volume : Measure Space3)) : Space3 → V) := by
  let F : Lp V 2 (volume : Measure Space3) := 𝓕⁻ (hf₂.toLp f)
  have hbounded : (Real.Lp.fourierTransformInv (memLp_one_iff_integrable.mpr hf).toLp :
      Space3 → V) = 𝓕⁻ f := Real.Lp.fourierTransformInv_toLp _
  have hcont : Continuous (𝓕⁻ f) := by
    rw [← hbounded]
    exact BoundedContinuousFunction.continuous _
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp F).locallyIntegrable (by norm_num))
  intro φ hφ hφc
  let ψ : Space3 → ℂ := Complex.ofRealCLM ∘ φ
  have hψc : HasCompactSupport ψ := hφc.comp_left (map_zero _)
  have hψ := Complex.ofRealCLM.contDiff.comp hφ
  let Ψ := hψc.toSchwartzMap hψ
  change (∫ x, Ψ x • 𝓕⁻ f x) = ∫ x, Ψ x • F x
  rw [integral_inverse_test hf Ψ]
  calc
    (∫ ξ, (𝓕⁻ Ψ) ξ • f ξ) = ∫ ξ, (𝓕⁻ Ψ) ξ • hf₂.toLp f ξ := by
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp] with ξ hξ
      rw [hξ]
    _ = ∫ x, Ψ x • F x := by
      have he := congrArg (fun T : TemperedDistribution Space3 V => T Ψ)
        (Lp.fourierInv_toTemperedDistribution_eq (hf₂.toLp f))
      simpa only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
        F] using he

private def dilationFactor (r : ℝ) : ℝ := r ^ (-3 / 2 : ℝ)

private theorem dilationFactor_sq {r : ℝ} (hr : 0 < r) :
    dilationFactor r ^ 2 * r ^ 3 = 1 := by
  unfold dilationFactor
  rw [← Real.rpow_mul_natCast hr.le, show (-3 / 2 : ℝ) * ↑(2 : ℕ) = -↑(3 : ℕ) by norm_num,
    Real.rpow_neg hr.le, Real.rpow_natCast,
    inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]

private def dilationRep (r : ℝ) (f : Space3 → V) (x : Space3) : V :=
  dilationFactor r • f (r⁻¹ • x)

private theorem dilation_qmp {r : ℝ} (hr : 0 < r) :
    Measure.QuasiMeasurePreserving (fun x : Space3 => r⁻¹ • x) volume volume :=
  Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hr.ne')

omit [CompleteSpace V] in
private theorem dilationRep_memLp {r : ℝ} (hr : 0 < r) {f : Space3 → V} (hf : MemLp f 2 volume) :
    MemLp (dilationRep r f) 2 volume := by
  have hm : AEStronglyMeasurable (dilationRep r f) volume :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving (dilation_qmp hr)).const_smul (dilationFactor r)
  apply (memLp_norm_iff hm).mp
  apply (memLp_two_iff_integrable_sq hm.norm).2
  have hi := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable.norm).1 hf.norm
  have hscale := hi.comp_smul (inv_ne_zero hr.ne')
  simpa only [dilationRep, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using
    hscale.const_mul (dilationFactor r ^ 2)

omit [InnerProductSpace ℂ V] [CompleteSpace V] in
private theorem toLp_norm_sq {f : Space3 → V} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [Lp.norm_toLp, ← lpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable]
  norm_num
  rw [← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

omit [CompleteSpace V] in
private theorem dilationRep_norm {r : ℝ} (hr : 0 < r) (f : Lp V 2 (volume : Measure Space3)) :
    ‖(dilationRep_memLp hr (Lp.memLp f)).toLp (dilationRep r f)‖ = ‖f‖ := by
  rw [← Lp.toLp_coeFn f (Lp.memLp f)]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [toLp_norm_sq, Lp.toLp_coeFn, dilationRep, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, integral_const_mul]
  have hf := toLp_norm_sq (Lp.memLp f)
  rw [Lp.toLp_coeFn] at hf
  rw [hf, Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖f x‖ ^ 2) hr.le, smul_eq_mul,
    finrank_euclideanSpace, Fintype.card_fin, ← mul_assoc, dilationFactor_sq hr, one_mul]

private def dilationIso {r : ℝ} (hr : 0 < r) :
    Lp V 2 (volume : Measure Space3) →ₗᵢ[ℂ] Lp V 2 (volume : Measure Space3) where
  toFun f := (dilationRep_memLp hr (Lp.memLp f)).toLp (dilationRep r f)
  map_add' := fun f g => by
    apply Lp.ext
    filter_upwards [(dilationRep_memLp hr (Lp.memLp (f + g))).coeFn_toLp,
      Lp.coeFn_add ((dilationRep_memLp hr (Lp.memLp f)).toLp (dilationRep r f))
        ((dilationRep_memLp hr (Lp.memLp g)).toLp (dilationRep r g)),
      (dilationRep_memLp hr (Lp.memLp f)).coeFn_toLp, (dilationRep_memLp hr (Lp.memLp g)).coeFn_toLp,
      (dilation_qmp hr).ae (Lp.coeFn_add f g)] with x hfg hsum hf hg ha
    rw [hfg, hsum, Pi.add_apply, hf, hg]
    simp only [dilationRep, Pi.add_apply, smul_add, ha]
  map_smul' := fun c f => by
    apply Lp.ext
    filter_upwards [(dilationRep_memLp hr (Lp.memLp (c • f))).coeFn_toLp,
      Lp.coeFn_smul c ((dilationRep_memLp hr (Lp.memLp f)).toLp (dilationRep r f)),
      (dilationRep_memLp hr (Lp.memLp f)).coeFn_toLp,
      (dilation_qmp hr).ae (Lp.coeFn_smul c f)] with x hcf hsm hf ha
    change _ = (⇑(c • (dilationRep_memLp hr (Lp.memLp f)).toLp (dilationRep r f))) x
    rw [hcf, hsm, Pi.smul_apply, hf]
    simpa only [dilationRep, Pi.smul_apply, ha] using smul_comm (dilationFactor r) c (f (r⁻¹ • x))
  norm_map' := dilationRep_norm hr

omit [CompleteSpace V] in
private theorem dilationIso_ae {r : ℝ} (hr : 0 < r) (f : Lp V 2 (volume : Measure Space3)) :
    ⇑(dilationIso hr f) =ᵐ[volume] dilationRep r f :=
  (dilationRep_memLp hr (Lp.memLp f)).coeFn_toLp

omit [CompleteSpace V] in
private theorem dilationIso_surjective {r : ℝ} (hr : 0 < r) :
    Function.Surjective (dilationIso (V := V) hr) := by
  intro f
  refine ⟨dilationIso (inv_pos.mpr hr) f, ?_⟩
  apply Lp.ext
  filter_upwards [dilationIso_ae hr (dilationIso (inv_pos.mpr hr) f),
    (dilation_qmp hr).ae (dilationIso_ae (inv_pos.mpr hr) f)] with x h₁ h₂
  rw [h₁]
  simp only [dilationRep]
  rw [h₂, dilationRep, inv_inv, smul_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have h : dilationFactor r * dilationFactor r⁻¹ = 1 := by
    rw [dilationFactor, dilationFactor, Real.inv_rpow hr.le,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hr _).ne']
  rw [h, one_smul]

private theorem radianUnit_pos : 0 < 2 * Real.pi := by positivity

/-- The inverse Fourier isometry in the radian convention of Frame.Fourier. -/
def rotorSpatialInverse (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] :
    Lp V 2 (volume : Measure Space3) ≃ₗᵢ[ℂ] Lp V 2 (volume : Measure Space3) :=
  (Lp.fourierTransformₗᵢ Space3 V).symm.trans
    (LinearIsometryEquiv.ofSurjective (dilationIso radianUnit_pos) (dilationIso_surjective radianUnit_pos))

theorem rotorSpatialInverse_ae {f : Space3 → V}
    (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    ⇑(rotorSpatialInverse V (hf₂.toLp f)) =ᵐ[volume] fun q =>
      (Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ • ∫ k : Space3, cis ⟪k,q⟫_ℝ • f k := by
  let r : ℝ := 2 * Real.pi
  have hr : 0 < r := radianUnit_pos
  change ⇑(dilationIso hr (𝓕⁻ (hf₂.toLp f))) =ᵐ[volume] _
  filter_upwards [dilationIso_ae hr (𝓕⁻ (hf₂.toLp f)),
    (dilation_qmp hr).ae (hilbert_fourierInv_ae_eq_Lp hf hf₂)] with q h₁ h₂
  rw [h₁, dilationRep, ← h₂, Real.fourierInv_eq']
  have hfactor : dilationFactor r = (Real.sqrt (r ^ 3))⁻¹ := by
    rw [dilationFactor, show (-3 / 2 : ℝ) = -(↑(3 : ℕ) * (1 / 2 : ℝ)) from by norm_num,
      Real.rpow_neg hr.le, Real.rpow_mul hr.le, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  rw [hfactor]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro k
  change Complex.exp (↑(r * ⟪k,r⁻¹ • q⟫_ℝ) * Complex.I) • f k = cis ⟪k,q⟫_ℝ • f k
  congr 1
  rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, cis, mul_comm]

end QG.Scalar.Records
