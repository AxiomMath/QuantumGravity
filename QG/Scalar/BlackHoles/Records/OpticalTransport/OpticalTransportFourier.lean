import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalLeakageKernel
import QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureOperator

/-! Exact Fourier action of the compactly supported transport correction. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff FourierTransform Interval

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open private normalizedApertureJacobian_fixed from QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureNormalizedFlow
open private fourier_eq_oscillatory from QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureImage

variable {d : Mesh} {R : ℝ}

/-- The correction to the incoming distance wave on the full line. -/
def opticalTransportCorrection (a : Aperture d R) (b : ℝ) (f : Wave) : Wave :=
  fun z => aperturePullback a b (Bplus f) z - Bplus f z

private def scaledOpticalIntegrand (a : Aperture d R) (b q : ℝ) (xp : ℝ × ℝ) : ℂ :=
  (Real.sqrt (normalizedApertureJacobian a (b, xp.1)) : ℂ) *
    cis ((Lw d R * xp.2) * normalizedApertureFlow a (b, xp.1) - Lw d R * q * xp.1) -
      cis ((Lw d R * xp.2 - Lw d R * q) * xp.1)

private theorem scaledOpticalIntegrand_continuous (a : Aperture d R) (hR : 0 < R) (b q : ℝ) :
    Continuous (scaledOpticalIntegrand a b q) := by
  have hG := (normalizedApertureFlow_contDiff a hR).continuous
  have hJ := (normalizedApertureJacobian_contDiff a hR).continuous
  have hc : Continuous cis :=
    ((continuous_const (y := Complex.I)).mul Complex.continuous_ofReal).cexp
  unfold scaledOpticalIntegrand
  fun_prop

private theorem scaledOpticalIntegrand_zero (a : Aperture d R) (hR : 0 < R)
    (b q p x : ℝ) (hx : x ∉ Icc (0.6 : ℝ) 5.4) :
    scaledOpticalIntegrand a b q (x, p) = 0 := by
  unfold scaledOpticalIntegrand
  rw [normalizedApertureFlow_fixed a hR b x hx, normalizedApertureJacobian_fixed a hR b x hx,
    Real.sqrt_one, Complex.ofReal_one, one_mul, ← sub_mul, sub_self]

theorem opticalLeakageKernel_continuous_input (a : Aperture d R) (hR : 0 < R) (b q : ℝ) :
    Continuous (fun p => opticalLeakageKernel a b (Lw d R * p) (Lw d R * q)) := by
  let K := scaledOpticalIntegrand a b q
  let μ := volume.restrict (Ioc (0 : ℝ) 6)
  let j := fun x => Real.sqrt (normalizedApertureJacobian a (b, x))
  have hj : Continuous j := Real.continuous_sqrt.comp
    ((normalizedApertureJacobian_contDiff a hR).continuous.comp (continuous_const.prodMk continuous_id))
  have hj' : Integrable (fun x => j x + 1) μ :=
    (hj.add continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hc : Continuous K := scaledOpticalIntegrand_continuous a hR b q
  have he (p : ℝ) :
      opticalLeakageKernel a b (Lw d R * p) (Lw d R * q) = ∫ x, K (x, p) ∂μ := by
    unfold opticalLeakageKernel
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6)]
    rfl
  simp_rw [he]
  refine continuous_of_dominated (bound := fun x => j x + 1) ?_ ?_ hj' ?_
  · exact fun p => (hc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · intro p
    refine ae_of_all _ fun x => (norm_sub_le _ _).trans_eq ?_
    simp only [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), j]
  · exact ae_of_all _ fun x => hc.comp (continuous_const.prodMk continuous_id)

/-- The physical Fourier transform of the transport correction is the
integral of the scaled kernel against the original spectrum. The
normalization is relative to the positive transform `Bplus`. -/
theorem opticalTransportCorrection_fourier (a : Aperture d R) (hR : 0 < R)
    (b q : ℝ) {f : Wave} (hf : Integrable f) :
    𝓕 (opticalTransportCorrection a b f) (q / (2 * Real.pi)) =
      (Lw d R : ℂ) / Real.sqrt (2 * Real.pi) *
        ∫ p, opticalLeakageKernel a (b / Lw d R) (Lw d R * p) (Lw d R * q) * f p := by
  let L := Lw d R
  let β := b / L
  let K := scaledOpticalIntegrand a β q
  let Z : ℂ := Real.sqrt (2 * Real.pi)
  let v := fun z => cis (-q * z) * opticalTransportCorrection a b f z
  have hL : 0 < L := Real.rpow_pos_of_pos hR _
  have hβ : L * β = b := by dsimp only [β]; field_simp [hL.ne']
  have hG (x : ℝ) : a.G b (L * x) = L * normalizedApertureFlow a (β, x) := by
    unfold normalizedApertureFlow
    change a.G b (L * x) = L * (a.G (L * β) (L * x) / L)
    rw [hβ]
    field_simp [hL.ne']
  have hJ (x : ℝ) : deriv (a.G b) (L * x) = normalizedApertureJacobian a (β, x) := by
    rw [normalizedApertureJacobian_eq a hR, hβ]
  have hcis : Continuous cis :=
    ((continuous_const (y := Complex.I)).mul Complex.continuous_ofReal).cexp
  have hcis_mul (s s' : ℝ) : cis s * cis s' = cis (s + s') := by
    simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hcalc (x : ℝ) : v (L * x) = (∫ p, K (x, p) * f p) / Z := by
    let U := (Real.sqrt (normalizedApertureJacobian a (β, x)) : ℂ)
    let A := fun p => cis (a.G b (L * x) * p) * f p
    let B := fun p => cis ((L * x) * p) * f p
    have ha : Integrable A := hf.bdd_mul (c := 1) (hcis.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun p => by simp only [cis, Complex.norm_exp_I_mul_ofReal, le_refl])
    have hb : Integrable B := hf.bdd_mul (c := 1) (hcis.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun p => by simp only [cis, Complex.norm_exp_I_mul_ofReal, le_refl])
    have hs (p : ℝ) :
        K (x, p) * f p = cis (-q * (L * x)) * (U * A p - B p) := by
      dsimp only [K, scaledOpticalIntegrand, A, B, U]
      rw [hG x]
      rw [mul_sub, sub_mul]
      congr 1
      · calc
          _ = (↑√(normalizedApertureJacobian a (β, x)) : ℂ) *
              (cis (-q * (L * x)) * cis (L * normalizedApertureFlow a (β, x) * p)) * f p := by
            rw [hcis_mul]
            have he : -q * (L * x) + L * normalizedApertureFlow a (β, x) * p =
                L * p * normalizedApertureFlow a (β, x) - L * q * x := by ring
            rw [he]
          _ = _ := by ring
      · rw [← mul_assoc, hcis_mul]
        congr 2
        ring
    unfold v opticalTransportCorrection aperturePullback
    rw [hJ x]
    change cis (-q * (L * x)) * (U * ((∫ p, A p) / Z) - (∫ p, B p) / Z) = _
    simp only [hs, integral_const_mul, integral_sub (ha.const_mul U) hb]
    ring
  have hi : Integrable (Function.uncurry (fun x p => K (x, p) * f p))
      ((volume.restrict (Ioc (0 : ℝ) 6)).prod volume) := by
    let j := fun x => Real.sqrt (normalizedApertureJacobian a (β, x))
    have hj : Continuous j := Real.continuous_sqrt.comp
      ((normalizedApertureJacobian_contDiff a hR).continuous.comp (continuous_const.prodMk continuous_id))
    have hj' : Integrable (fun x => j x + 1) (volume.restrict (Ioc (0 : ℝ) 6)) :=
      (hj.add continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine (hj'.mul_prod hf.norm).mono'
      ((scaledOpticalIntegrand_continuous a hR β q).aestronglyMeasurable.mul
        hf.aestronglyMeasurable.comp_snd) (ae_of_all _ fun z => ?_)
    change ‖K z * f z.2‖ ≤ (j z.1 + 1) * ‖f z.2‖
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans_eq ?_) (norm_nonneg _)
    simp only [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), j]
  have hvanish (x : ℝ) (hx : x ∉ Ioc (0 : ℝ) 6) : v (L * x) = 0 := by
    have hx' : x ∉ Icc (0.6 : ℝ) 5.4 := fun hh => hx ⟨by linarith [hh.1], by linarith [hh.2]⟩
    rw [hcalc]
    simp [K, scaledOpticalIntegrand_zero a hR β q _ x hx']
  rw [fourier_eq_oscillatory]
  change (∫ z, v z) = _
  have hscale : (∫ z, v z) = L • ∫ x, v (L * x) := by
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hL), smul_smul,
      mul_inv_cancel₀ hL.ne', one_smul]
  rw [hscale, ← setIntegral_eq_integral_of_forall_compl_eq_zero hvanish]
  simp only [hcalc, integral_div]
  have hswap := integral_integral_swap hi
  change (∫ x in Ioc (0 : ℝ) 6, ∫ p, K (x, p) * f p) =
    ∫ p, ∫ x in Ioc (0 : ℝ) 6, K (x, p) * f p at hswap
  rw [hswap, Complex.real_smul]
  have he :
      (∫ p, ∫ x in Ioc (0 : ℝ) 6, K (x, p) * f p) =
        ∫ p, opticalLeakageKernel a β (L * p) (L * q) * f p := by
    apply integral_congr_ae
    refine ae_of_all _ fun p => ?_
    dsimp only
    rw [integral_mul_const, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6)]
    rfl
  rw [he]
  change (L : ℂ) * (_ / Z) = (L : ℂ) / Z * _
  ring

end QG.Scalar.Records
