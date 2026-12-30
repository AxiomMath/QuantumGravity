import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierKirchhoffMultiplier
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierPhaseMean
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierSlowMultipliers
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxPhysicalEnd
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Zero-mode readout and the spatial Kirchhoff formula at the Fourier multiplier. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal InnerProductSpace Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cis_add' from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxPhysicalEnd
open private modeMass_le_weighted from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxProductReconstruct
open private cutPrice_finite from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource

private theorem continuous_carrierPlane (x : Space3) : Continuous (fun k : Space3 => cis ⟪k,x⟫_ℝ) := by
  unfold cis
  fun_prop

private theorem integrable_carrierPlane_mul (x : Space3) {g : Space3 → ℂ}
    (hg : Integrable g volume) : Integrable (fun k => cis ⟪k,x⟫_ℝ * g k) volume :=
  hg.mono ((continuous_carrierPlane x).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (.of_forall fun k => by simp [cis, Complex.norm_exp_I_mul_ofReal])

/-- The physical Fourier value of the zero angular mode. -/
def carrierMeanReadout (f : ModeDensity) (x : Space3) : ℂ :=
  (auxFourierNormalization : ℂ) * ∫ k, cis ⟪k,x⟫_ℝ * f 0 k

theorem carrierMeanReadout_congr {f g : ModeDensity} (h : f 0 =ᵐ[volume] g 0) (x : Space3) :
    carrierMeanReadout f x = carrierMeanReadout g x := by
  unfold carrierMeanReadout
  exact congrArg _ (integral_congr_ae (h.mono fun k hk => congrArg (cis ⟪k,x⟫_ℝ * ·) hk))

theorem carrierMeanReadout_enorm_le {f : ModeDensity} (x : Space3)
    (hf : AEStronglyMeasurable (f 0) volume) :
    ‖carrierMeanReadout f x‖ₑ ≤ ‖(auxFourierNormalization : ℂ)‖ₑ * modeSourceNorm 0 1 f := by
  rw [carrierMeanReadout, enorm_mul]
  apply mul_le_mul_right _ _
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have he : weightedMode 0 f 0 = f 0 := by ext k; simp [weightedMode, auxModeWeight]
  rw [show modeSourceNorm 0 1 f = ∑' l : ℤ, eLpNorm (weightedMode 0 f l) 1 volume from rfl]
  refine le_trans ?_ (ENNReal.le_tsum (f := fun l : ℤ => eLpNorm (weightedMode 0 f l) 1 volume) 0)
  rw [he, eLpNorm_one_eq_lintegral_enorm hf]
  simp only [enorm_mul, cis, ← ofReal_norm (Complex.exp _), Complex.norm_exp_I_mul_ofReal,
    ENNReal.ofReal_one, one_mul, le_refl]

theorem carrierMeanReadout_add {f g : ModeDensity} (x : Space3)
    (hf : Integrable (f 0) volume) (hg : Integrable (g 0) volume) :
    carrierMeanReadout (f + g) x = carrierMeanReadout f x + carrierMeanReadout g x := by
  simp only [carrierMeanReadout, Pi.add_apply, mul_add]
  rw [integral_add (integrable_carrierPlane_mul x hf) (integrable_carrierPlane_mul x hg), mul_add]

theorem carrierMeanReadout_sub {f g : ModeDensity} (x : Space3)
    (hf : Integrable (f 0) volume) (hg : Integrable (g 0) volume) :
    carrierMeanReadout (f - g) x = carrierMeanReadout f x - carrierMeanReadout g x := by
  simp only [carrierMeanReadout, Pi.sub_apply, mul_sub]
  rw [integral_sub (integrable_carrierPlane_mul x hf) (integrable_carrierPlane_mul x hg), mul_sub]

private theorem sourceMean_integrable (f : HarmonicLp 1) :
    Integrable (sourceDensity 0 f 0) volume :=
  (modeSourceNorm_L1_integrable
    (fun l => (sourceDensity_measurable 0 f l).aestronglyMeasurable)
    ((modeSourceNorm_sourceDensity 0 f).trans_lt enorm_lt_top)).1 0

private def carrierMeanSourceCLM (x : Space3) : HarmonicLp 1 →L[ℂ] ℂ := by
  refine LinearMap.mkContinuous
    { toFun := fun f => carrierMeanReadout (sourceDensity 0 f) x
      map_add' := fun f g => (carrierMeanReadout_congr (sourceDensity_add 0 f g 0) x).trans
        (carrierMeanReadout_add x (sourceMean_integrable f) (sourceMean_integrable g))
      map_smul' := fun a f => ?_ }
    ‖(auxFourierNormalization : ℂ)‖ (fun f => ?_)
  · rw [carrierMeanReadout_congr (sourceDensity_smul 0 a f 0) x]
    simp only [carrierMeanReadout, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm (cis _), integral_const_mul]
    ring
  · change ‖carrierMeanReadout (sourceDensity 0 f) x‖ ≤ _
    have h := carrierMeanReadout_enorm_le x (sourceDensity_measurable 0 f 0).aestronglyMeasurable
    rw [modeSourceNorm_sourceDensity] at h
    simpa only [ENNReal.toReal_mul, toReal_enorm] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top) h

/-- The cutoff makes zero-mode point evaluation continuous on the original
cylindrical L² space. -/
def carrierCutMeanReadout (n : ℕ) (x : Space3) : CylinderL2 →L[ℂ] ℂ :=
  (carrierMeanSourceCLM x).comp (cylinderCutToSource 0 n (Or.inl rfl))

theorem carrierCutMeanReadout_apply (n : ℕ) (x : Space3) (f : CylinderL2) :
    carrierCutMeanReadout n x f = carrierMeanReadout (fun l k => cylinderCut n f (l,k)) x :=
  carrierMeanReadout_congr (cylinderCutToSource_density 0 n (Or.inl rfl) f 0) x

theorem integrable_cylinderCut_zeroMode (n : ℕ) (f : CylinderL2) :
    Integrable (fun k => cylinderCut n f (0,k)) volume :=
  (sourceMean_integrable (cylinderCutToSource 0 n (Or.inl rfl) f)).congr
    (cylinderCutToSource_density 0 n (Or.inl rfl) f 0)

theorem evalMode_carrierMeanMode (Q θ : ℝ) (f : ModeDensity) (x : Space3) :
    evalMode Q (carrierMeanMode f) θ x = carrierMeanReadout f x := by
  unfold evalMode carrierMeanReadout
  congr 1
  rw [tsum_eq_single (0 : ℤ)]
  · simp [auxFourierMode, carrierMeanMode]
  · intro l hl
    simp [auxFourierMode, carrierMeanMode, hl]

/-- The sine multiplier on the zero angular mode reconstructs the
signed spherical wave kernel in physical space. -/
theorem carrierMeanReadout_cylinderSineMultiplier (Q r : ℝ) (f : ModeDensity) (x : Space3)
    (hf : Integrable (f 0) volume) :
    carrierMeanReadout (fun l k => cylinderSineMultiplier Q r (l,k) * f l k) x =
      (r : ℂ) * ∫ ω, carrierMeanReadout f (x + r • ω) ∂carrierKirchhoffSphere := by
  let _ : IsProbabilityMeasure carrierKirchhoffSphere := carrierKirchhoffSphere_probability
  let K (p : Space3 × Space3) := cis ⟪p.1,x + r • p.2⟫_ℝ * f 0 p.1
  have hK : Integrable K ((volume : Measure Space3).prod carrierKirchhoffSphere) := by
    refine (hf.comp_fst _).mono ?_ (.of_forall fun p => ?_)
    · have hc : Continuous fun p : Space3 × Space3 => cis ⟪p.1,x + r • p.2⟫_ℝ := by
        unfold cis
        fun_prop
      exact hc.aestronglyMeasurable.mul (hf.comp_fst _).aestronglyMeasurable
    · simp [K, cis, Complex.norm_exp_I_mul_ofReal]
  have hswap : (∫ ω, (∫ k, K (k,ω)) ∂carrierKirchhoffSphere) =
      ∫ k, ∫ ω, K (k,ω) ∂carrierKirchhoffSphere :=
    (integral_integral_swap hK).symm
  simp only [carrierMeanReadout]
  rw [integral_const_mul]
  change _ = (r : ℂ) * ((auxFourierNormalization : ℂ) *
    ∫ ω, (∫ k, K (k,ω)) ∂carrierKirchhoffSphere)
  rw [hswap, mul_left_comm (r : ℂ)]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun k => ?_
  have hsplit : (∫ ω, K (k,ω) ∂carrierKirchhoffSphere) =
      (cis ⟪k,x⟫_ℝ * f 0 k) * ∫ ω, cis ⟪k,r • ω⟫_ℝ ∂carrierKirchhoffSphere := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine .of_forall fun ω => ?_
    simp only [K, inner_add_right, cis_add']
    ring
  dsimp only
  rw [hsplit, mul_left_comm (r : ℂ), carrierKirchhoffSphere_cylinderSineMultiplier_mean]
  ring

theorem continuous_carrierMeanReadout {f : ModeDensity} (hf : Integrable (f 0) volume) :
    Continuous (carrierMeanReadout f) := by
  apply continuous_const.mul
  refine continuous_of_dominated
    (fun x => (integrable_carrierPlane_mul x hf).aestronglyMeasurable)
    (fun x => .of_forall fun k => ?_) hf.norm (.of_forall fun k => ?_)
  · simp [cis, Complex.norm_exp_I_mul_ofReal]
  · unfold cis
    fun_prop

private theorem integral_cis_int_mul_ne_zero (l : ℤ) (hl : l ≠ 0) :
    (∫ θ : ℝ in 0..2 * Real.pi, cis ((l : ℝ) * θ)) = 0 := by
  let c : ℂ := Complex.I * (l : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hl)
  have he (θ : ℝ) : cis ((l : ℝ) * θ) = Complex.exp (c * θ) := by
    simp [cis, c, mul_assoc]
  simp_rw [he, integral_exp_mul_complex hc]
  have hper : c * ((2 * Real.pi : ℝ) : ℂ) = (l : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [c, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [hper, Complex.exp_int_mul_two_pi_mul_I]
  simp

/-- Extraction of the zero Fourier mode agrees with the physical phase
average, also in translated phase coordinates. -/
theorem carrierPhaseMean_evalMode (Q : ℝ) (f : ModeDensity) (x : Space3)
    (hm : ∀ l, AEStronglyMeasurable (f l) volume) (hf : modeSourceNorm 0 1 f < ∞) :
    carrierPhaseMean (2 * Real.pi) (fun θ => (evalMode Q f θ x).re) =
      (carrierMeanReadout f x).re := by
  let P := 2 * Real.pi
  have hP : 0 < P := by dsimp [P]; positivity
  let G (l : ℤ) (θ : ℝ) := auxFourierMode Q f θ x l
  let A (l : ℤ) : ℂ := ∫ k, cis ⟪k,x⟫_ℝ * f l k
  have hG (l : ℤ) (θ : ℝ) : G l θ = cis ((l : ℝ) * θ) * (cis ((l : ℝ) * (Q * x 2)) * A l) := by
    change auxFourierMode Q f θ x l = _
    rw [auxFourierMode_eq_phase_mul, mul_add, cis_add', mul_assoc]
  have hcont (l : ℤ) : Continuous (G l) := by
    rw [show G l = _ from funext (hG l)]
    unfold cis
    fun_prop
  obtain ⟨_, hmass⟩ := modeSourceNorm_L1_integrable hm hf
  have hA : Summable (fun l => ‖A l‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => by
      apply (norm_integral_le_integral_norm _).trans
      simp [cis, Complex.norm_exp_I_mul_ofReal]) hmass
  have hGnorm (l : ℤ) (θ : ℝ) : ‖G l θ‖ = ‖A l‖ := by
    simp_rw [hG, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul]
  have hGs : Summable (fun l => ∫ θ in Ioc 0 P, ‖G l θ‖) := by
    simp_rw [hGnorm, setIntegral_const, Real.volume_real_Ioc_of_le hP.le, sub_zero, smul_eq_mul]
    exact hA.mul_left P
  have hInt : ∀ l, IntegrableOn (G l) (Ioc 0 P) := fun l =>
    intervalIntegrable_iff_integrableOn_Ioc_of_le hP.le |>.mp ((hcont l).intervalIntegrable _ _)
  have hsum : (∫ θ in 0..P, ∑' l, G l θ) = ∑' l, ∫ θ in 0..P, G l θ := by
    simp_rw [intervalIntegral.integral_of_le hP.le]
    exact (integral_tsum_of_summable_integral_norm hInt hGs).symm
  have hz : (∫ θ in 0..P, evalMode Q f θ x) = (P : ℂ) * carrierMeanReadout f x := by
    change (∫ θ in 0..P, (auxFourierNormalization : ℂ) * ∑' l, G l θ) = _
    rw [intervalIntegral.integral_const_mul, hsum, tsum_eq_single (0 : ℤ)]
    · simp [hG, cis, intervalIntegral.integral_const, carrierMeanReadout, A]
      ring
    · intro l hl
      simp_rw [hG, intervalIntegral.integral_mul_const]
      exact mul_eq_zero.mpr (Or.inl (integral_cis_int_mul_ne_zero l hl))
  have hEval : IntervalIntegrable (fun θ => evalMode Q f θ x) volume 0 P := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hP.le]
    have h : IntegrableOn (fun θ => ∑' l, G l θ) (Ioc 0 P) := by
      apply (integrable_const (∑' l, ‖A l‖)).mono'
      · exact AEStronglyMeasurable.tsum fun l => (hInt l).aestronglyMeasurable
      · refine .of_forall fun θ => ?_
        have ha : Summable (fun l => ‖G l θ‖) := by simpa only [hGnorm] using hA
        simpa only [hGnorm] using norm_tsum_le_tsum_norm ha
    exact h.const_mul _
  unfold carrierPhaseMean
  rw [div_eq_inv_mul]
  change P⁻¹ * (∫ θ in 0..P, Complex.reCLM (evalMode Q f θ x)) = _
  rw [Complex.reCLM.intervalIntegral_comp_comm hEval, hz, Complex.reCLM_apply,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← mul_assoc,
    inv_mul_cancel₀ hP.ne', one_mul]


/-- For cylindrical L² data the cutoff supplies the integrability needed
to interpret its bounded mean readout as a physical phase average. -/
theorem carrierPhaseMean_evalMode_cylinderCut (Q : ℝ) (n : ℕ) (f : CylinderL2) (x : Space3) :
    carrierPhaseMean (2 * Real.pi)
      (fun θ => (evalMode Q (fun l k => cylinderCut n f (l,k)) θ x).re) =
        (carrierCutMeanReadout n x f).re := by
  have hm (l : ℤ) : Measurable (fun k => cylinderCut n f (l,k)) :=
    (Lp.stronglyMeasurable (cylinderCut n f)).measurable.comp (measurable_const.prodMk measurable_id)
  rw [carrierPhaseMean_evalMode Q _ x (fun l => (hm l).aestronglyMeasurable) (cutPrice_finite 0 n f).1,
    carrierCutMeanReadout_apply]

/-- The ordinary spatial derivative of the physical mean is the zero-mode
readout of the ordinary spatial Fourier derivative. -/
theorem fderiv_carrierMeanReadout_apply_axis (f : ModeDensity) (x : Space3) (i : Axis)
    (hf : ∀ l, Measurable (f l)) (hW : modeSourceNorm 1 1 f < ∞) :
    fderiv ℝ (carrierMeanReadout f) x (axis i) =
      carrierMeanReadout (phaseModeDerivative 0 i f) x := by
  let g := carrierMeanMode f
  have hg := carrierMeanMode_measurable hf
  have hW' : modeSourceNorm 1 1 g < ∞ := (modeSourceNorm_mean_le 1 1 hf).trans_lt hW
  have h₀ : modeSourceNorm 0 1 g < ∞ := by
    refine (ENNReal.tsum_le_tsum fun l => ?_).trans_lt hW'
    rw [show weightedMode 0 g l = g l by ext k; simp [weightedMode, auxModeWeight] ]
    exact modeMass_le_weighted 1 (hg l).aestronglyMeasurable
  have hi : Integrable (fun p : PhaseFrequency => g p.1 p.2) phaseFrequencyMeasure := by
    have h := modeIntegrable_phaseFrequency hg h₀
    simpa only [weightedMode, auxModeWeight, pow_zero, Complex.ofReal_one, one_mul] using h
  have hD := phaseFrequency_firstMoment 0 hg hW'
  have he : evalMode 0 g 0 = carrierMeanReadout f := funext (evalMode_carrierMeanMode 0 0 f)
  rw [← he, fderiv_evalMode_apply_axis 0 0 x i hg hi hD]
  have he' : phaseModeDerivative 0 i g = carrierMeanMode (phaseModeDerivative 0 i f) := by
    funext l k
    by_cases hl : l = 0 <;> simp [g, carrierMeanMode, phaseModeDerivative, hl]
  rw [he', evalMode_carrierMeanMode]

end QG.Scalar.Geometry.AuxiliaryPrice
