import QG.Scalar.Measurements.Area.Resolvent.OrbitProfiles

/-! Fourier representation of the mixed interior and exterior logit kernel. -/

noncomputable section

open Filter MeasureTheory FourierTransform QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ComplexConjugate Convolution FourierTransform

namespace QG.Scalar.Measurements.Area.Resolvent

open private areaFourierProfile areaFourierProfile_integrable areaFourierProfile_memLp
  areaFourierProfile_raw areaFourierProfile_scale areaFourier_plancherel areaIntegral_ofReal
  angularScale angularScale_pos from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitFourier

private def mixedLogitKernel (u : ℝ) : ℝ := 1 / (4 * Real.cosh (u/2)^2)

private theorem mixedLogitKernel_integrable : Integrable mixedLogitKernel := by
  have h : (∫ u, (mixedLogitKernel u : ℂ)) = 1 := by
    simpa [mixedLogitKernel, cis] using areaSignedMonopole_reflected_mixedKernel_fourier 0
  have hi : Integrable (fun u => (mixedLogitKernel u : ℂ)) := by
    by_contra hn
    rw [integral_undef hn] at h
    norm_num at h
  exact hi.re

/-- Plancherel and convolution express the mixed logit kernel with the
covariance weight times the modular half-power on angular frequency. -/
theorem mixedLogit_fourier (c : Constants) (f g : AreaMonopoleLogitTest) :
    (∫ p, (areaMonopoleLogitWeight c p : ℂ) *
        (conj (transform1 f.1 p) * ((areaMonopoleLogitHalf p : ℂ) * transform1 g.1 p))) =
      ((1 / (Real.pi*c.hbar) *
        ∫ u, f.1 u * ∫ z, g.1 z * mixedLogitKernel (u-z) : ℝ) : ℂ) := by
  let F := areaFourierProfile f.1
  let G := areaFourierProfile g.1
  let K := areaFourierProfile mixedLogitKernel
  let C := G ⋆[ContinuousLinearMap.mul ℂ ℂ] K
  let a : ℂ := ((1 / (Real.pi*c.hbar) : ℝ) : ℂ)
  have hf : Integrable f.1 := f.2.2.continuous.integrable_of_hasCompactSupport f.2.1
  have hg : Integrable g.1 := g.2.2.continuous.integrable_of_hasCompactSupport g.2.1
  have hG : Integrable G := areaFourierProfile_integrable hg
  have hK : Integrable K := areaFourierProfile_integrable mixedLogitKernel_integrable
  have hC : Integrable C := hG.integrable_convolution _ hK
  have hm (u z : ℝ) : ‖g.1 z * mixedLogitKernel (u-z)‖ ≤ (1/4) * ‖g.1 z‖ := by
    rw [norm_mul, mul_comm ((1/4 : ℝ)),
      Real.norm_of_nonneg (show 0 ≤ mixedLogitKernel (u-z) by unfold mixedLogitKernel; positivity)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold mixedLogitKernel
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
    nlinarith [Real.one_le_cosh ((u-z)/2)]
  have hci (u : ℝ) : Integrable (fun z => g.1 z * mixedLogitKernel (u-z)) :=
    (hg.norm.const_mul (1/4)).mono' (by
      apply (g.2.2.continuous.mul _).aestronglyMeasurable
      unfold mixedLogitKernel
      exact continuous_const.div (by fun_prop) (fun _ => by positivity)) (ae_of_all _ (hm u))
  have hCr (u : ℝ) : C u = ((∫ z, g.1 z * mixedLogitKernel (u-z) : ℝ) : ℂ) := by
    change (∫ z, (g.1 z : ℂ) * (mixedLogitKernel (u-z) : ℂ)) = _
    simpa only [Complex.ofReal_mul] using areaIntegral_ofReal (hci u)
  let D : ℝ := (1/4) * ∫ z, ‖g.1 z‖
  have hD (u : ℝ) : ‖C u‖ ≤ D := by
    rw [hCr, Complex.norm_real]
    exact (norm_integral_le_of_norm_le (hg.norm.const_mul (1/4)) (ae_of_all _ (hm u))).trans_eq
      (integral_const_mul _ _)
  have hC₂ : MemLp C 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hC.aestronglyMeasurable).2
    refine (hC.norm.const_mul D).mono' (hC.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), pow_two, mul_comm D]
    exact mul_le_mul_of_nonneg_left (hD u) (norm_nonneg _)
  have hF₂ : MemLp F 2 volume :=
    areaFourierProfile_memLp (f.2.2.continuous.memLp_of_hasCompactSupport f.2.1)
  have hPl := (areaFourier_plancherel (areaFourierProfile_integrable hf) hC hF₂ hC₂).2
  let Z (p : ℝ) : ℂ := (areaMonopoleLogitWeight c p : ℂ) *
    (conj (transform1 f.1 p) * ((areaMonopoleLogitHalf p : ℂ) * transform1 g.1 p))
  have hfour (k : ℝ) : a * (conj (𝓕 F k) * 𝓕 C k) = (angularScale : ℂ) * Z (angularScale*k) := by
    have hGf : 𝓕 C k = 𝓕 G k * 𝓕 K k := by
      rw [Real.fourier_mul_convolution_eq hG hK]
    have hM : a * 𝓕 K k = ((areaMonopoleLogitWeight c (angularScale*k) *
        areaMonopoleLogitHalf (angularScale*k) : ℝ) : ℂ) := by
      change a * 𝓕 (areaFourierProfile mixedLogitKernel) k = _
      rw [areaFourierProfile_raw]
      exact areaMonopoleLogitWeight_mixed c (angularScale*k)
    rw [hGf]
    change a * (conj (𝓕 (areaFourierProfile f.1) k) *
      (𝓕 (areaFourierProfile g.1) k * 𝓕 K k)) = _
    rw [areaFourierProfile_scale hf, areaFourierProfile_scale hg]
    simp only [map_mul, Complex.conj_ofReal]
    calc
      _ = (Real.sqrt angularScale : ℂ)^2 *
          (conj (transform1 f.1 (angularScale*k)) * transform1 g.1 (angularScale*k)) *
          (a * 𝓕 K k) := by ring
      _ = _ := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt angularScale_pos.le, hM]
        simp only [Z, Complex.ofReal_mul]
        ring
  have hScale : (∫ k, (angularScale : ℂ) * Z (angularScale*k)) = ∫ p, Z p := by
    rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr angularScale_pos),
      Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ angularScale_pos.ne', Complex.ofReal_one, one_mul]
  change (∫ p, Z p) = _
  rw [← hScale]
  simp_rw [← hfour]
  rw [integral_const_mul, hPl]
  have hMInt : Integrable (fun u => f.1 u * ∫ z, g.1 z * mixedLogitKernel (u-z)) := by
    have h := (hF₂.integrable_mul hC₂).re
    refine h.congr (ae_of_all _ fun u => ?_)
    change (F u * C u).re = _
    rw [hCr]
    change ((f.1 u : ℂ) * _).re = _
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hPhysical : (∫ u, conj (F u) * C u) =
      ((∫ u, f.1 u * ∫ z, g.1 z * mixedLogitKernel (u-z) : ℝ) : ℂ) := by
    refine (integral_congr_ae (ae_of_all _ fun u => ?_)).trans (areaIntegral_ofReal hMInt)
    rw [hCr]
    change conj (f.1 u : ℂ) * _ = _
    rw [Complex.conj_ofReal, Complex.ofReal_mul]
  rw [hPhysical, ← Complex.ofReal_mul]

end QG.Scalar.Measurements.Area.Resolvent
