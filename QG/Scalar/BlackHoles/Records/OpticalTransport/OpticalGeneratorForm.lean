import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalFourierCarrier
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The first-order half-density generator has the installed symmetric
optical form, with the sign fixed by positive angular frequency. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate Topology ContDiff SchwartzMap

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open private momentum optical_momentum_band optical_band_integrable optical_Bplus_smul optical_Bplus_continuous
  opticalWeight opticalWeight_continuous opticalWeight_compact opticalZIntegrand optical_z_eq
  from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalForms
open private slitVelocity slitVelocity_regular from QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureFlowGeometry
open private powerBplus_hasDerivAt from QG.Scalar.BlackHoles.Records.Histories.PoweredInteriorPower
open private opticalFourierOnSchwartz opticalFourierOnSchwartz_apply from
  QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalFourierCarrier
open private opticalBplus_smooth from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalTransportSpectrum

variable {d : Mesh} {R : ℝ}

private theorem Bplus_hasDerivAt_momentum {f : Wave} (hi : Integrable f)
    (hm : Integrable (momentum f)) (x : ℝ) :
    HasDerivAt (Bplus f) (Complex.I * Bplus (momentum f) x) x := by
  have h := (powerBplus_hasDerivAt hi hm (-x)).scomp x ((hasDerivAt_id' x).neg)
  have he : (fun p : ℝ => (-Complex.I * (p : ℂ)) * f p) = -Complex.I • (momentum f) :=
    funext fun _ => mul_assoc _ _ _
  rw [he] at h
  simpa only [Function.comp_def, id_eq, neg_neg, optical_Bplus_smul, Pi.smul_apply,
    Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one, smul_eq_mul,
    neg_mul, one_mul] using h

private theorem opticalTransport_zForm_of_integrable (a : Aperture d R) (hR : 0 < R)
    {f g : Wave} (hf : Integrable f) (hfm : Integrable (momentum f))
    (hg : Integrable g) (hgm : Integrable (momentum g))
    (hfC : ContDiff ℝ 1 (Bplus f)) (hgC : ContDiff ℝ 1 (Bplus g)) :
    Complex.I * (∫ x, conj (Bplus f x) * apertureTransportVector a (Bplus g) x) =
      zForm a f g := by
  let F := Bplus f
  let G := Bplus g
  let V := opticalWeight a
  let J : Wave := fun x => conj (F x) * V x * G x
  have hvr (x : ℝ) : HasDerivAt V (↑(deriv (slitVelocity a) x) : ℂ) x :=
    ((slitVelocity_regular a hR).2.differentiable (by norm_num) x).hasDerivAt.ofReal_comp
  have hv (x : ℝ) : HasDerivAt V (deriv V x) x := (hvr x).differentiableAt.hasDerivAt
  have hv' (x : ℝ) : deriv V x = (↑(deriv (slitVelocity a) x) : ℂ) := (hvr x).deriv
  have hJ (x : ℝ) : HasDerivAt J
      ((conj (Complex.I * Bplus (momentum f) x) * V x + conj (F x) * deriv V x) * G x +
        conj (F x) * V x * (Complex.I * Bplus (momentum g) x)) x := by
    have hu := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x
      (Bplus_hasDerivAt_momentum hf hfm x)
    exact (hu.mul (hv x)).mul (Bplus_hasDerivAt_momentum hg hgm x)
  have hJs : HasCompactSupport J := ((opticalWeight_compact a hR).mul_left).mul_right
  have hJc : ContDiff ℝ 1 J := by
    exact (((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp
      hfC).mul
      (Complex.ofRealCLM.contDiff.comp (slitVelocity_regular a hR).2)).mul
      hgC
  have hJi : Integrable (deriv J) :=
    (hJc.continuous_deriv le_rfl).integrable_of_hasCompactSupport hJs.deriv
  have hzero : (∫ x, deriv J x) = 0 := by
    obtain ⟨l, hl⟩ := hJs.bddBelow
    obtain ⟨r, hr⟩ := hJs.bddAbove
    have hbot : Tendsto J atBot (𝓝 (0 : ℂ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_atBot l] with x hx
      exact (image_eq_zero_of_notMem_tsupport (fun h => (not_le_of_gt hx) (hl h))).symm
    have htop : Tendsto J atTop (𝓝 (0 : ℂ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop r] with x hx
      exact (image_eq_zero_of_notMem_tsupport (fun h => (not_le_of_gt hx) (hr h))).symm
    rw [integral_of_hasDerivAt_of_tendsto
      (fun x => (hJ x).differentiableAt.hasDerivAt) hJi hbot htop, sub_self]
  have hZ : Integrable (opticalZIntegrand a f g) := by
    unfold opticalZIntegrand
    have hC := (opticalWeight_continuous a).mul
      (((Complex.continuous_conj.comp (optical_Bplus_continuous hfm)).mul hgC.continuous).add
      ((Complex.continuous_conj.comp hfC.continuous).mul (optical_Bplus_continuous hgm)))
    exact hC.integrable_of_hasCompactSupport ((opticalWeight_compact a hR).mul_right)
  have hpoint (x : ℝ) : Complex.I * (conj (F x) * apertureTransportVector a G x) =
      -opticalZIntegrand a f g x / 2 + (Complex.I / 2) * deriv J x := by
    rw [(hJ x).deriv, hv']
    have hx : deriv G x = Complex.I * Bplus (momentum g) x := (Bplus_hasDerivAt_momentum hg hgm x).deriv
    unfold apertureTransportVector opticalZIntegrand
    rw [hx, map_mul, Complex.conj_I, Complex.ofReal_div, Complex.ofReal_ofNat]
    change Complex.I * (conj (F x) * (V x * (Complex.I * Bplus (momentum g) x) +
      (↑(deriv (slitVelocity a) x) : ℂ) / 2 * G x)) = _
    linear_combination (conj (F x) * V x * Bplus (momentum g) x / 2 +
      conj (Bplus (momentum f) x) * V x * G x / 2) * Complex.I_sq
  change Complex.I * (∫ x, conj (F x) * apertureTransportVector a G x) = _
  rw [← integral_const_mul, optical_z_eq]
  simp_rw [hpoint]
  have hZi : Integrable (fun x => -opticalZIntegrand a f g x / 2) :=
    hZ.neg.div_const (2 : ℂ)
  rw [integral_add hZi (hJi.const_mul (Complex.I / 2)), integral_div,
    integral_const_mul, hzero, mul_zero, add_zero]
  exact congrArg (fun z : ℂ => z / 2) (integral_neg (f := opticalZIntegrand a f g))


/-- Integrating the whole-line infinitesimal transport against a
positive-band test wave gives the exact installed (Z)-form. -/
theorem opticalTransport_zForm (a : Aperture d R) (hR : 0 < R) {f g : Wave}
    (hf : positiveBand f) (hg : positiveBand g) :
    Complex.I * (∫ x, conj (Bplus f x) * apertureTransportVector a (Bplus g) x) =
      zForm a f g :=
  opticalTransport_zForm_of_integrable a hR (optical_band_integrable hf)
    (optical_band_integrable (optical_momentum_band hf))
    (optical_band_integrable hg) (optical_band_integrable (optical_momentum_band hg))
    ((opticalBplus_smooth hf).of_le (by simp)) ((opticalBplus_smooth hg).of_le (by simp))

private def opticalSchwartzMomentum (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ Complex.ofReal f

private theorem opticalSchwartzMomentum_eq (f : 𝓢(ℝ, ℂ)) :
    (opticalSchwartzMomentum f : Wave) = momentum f :=
  SchwartzMap.smulLeftCLM_apply Complex.hasTemperateGrowth_ofReal f

/-- The same generator form applies to the discarded Schwartz spectrum,
including frequencies outside the aperture band. -/
theorem opticalTransport_zForm_schwartz (a : Aperture d R) (hR : 0 < R) (f g : 𝓢(ℝ, ℂ)) :
    Complex.I * (∫ x, conj (Bplus f x) * apertureTransportVector a (Bplus g) x) =
      zForm a f g := by
  have hf : ContDiff ℝ 1 (Bplus f) := by
    rw [← funext (opticalFourierOnSchwartz_apply f)]
    exact (opticalFourierOnSchwartz f).smooth 1
  have hg : ContDiff ℝ 1 (Bplus g) := by
    rw [← funext (opticalFourierOnSchwartz_apply g)]
    exact (opticalFourierOnSchwartz g).smooth 1
  refine opticalTransport_zForm_of_integrable a hR f.integrable ?_ g.integrable ?_ hf hg
  · rw [← opticalSchwartzMomentum_eq f]
    exact (opticalSchwartzMomentum f).integrable
  · rw [← opticalSchwartzMomentum_eq g]
    exact (opticalSchwartzMomentum g).integrable

end QG.Scalar.Records
