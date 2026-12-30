import QG.Scalar.Scattering.SoftLimits.Packets.SoftRestEnergyMeasure
import QG.Scalar.Scattering.SoftLimits.Packets.SoftUniformHilbertSchmidt

/-! A single soft-energy pole integrates to the logarithmic band length
in the boost-invariant marked-leg measure. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

/-- Integrate an inverse rest-energy bound against the laboratory
three-body fibre and its exact soft-leg weight. -/
theorem lintegral_restSoftBand_bound {P : Four} (hP : ‖P.2‖ < P.1)
    {lo hi B : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) (hB : 0 ≤ B)
    (K : Space3 → Angle → ℂ)
    (hbound : ∀ k ∈ threeBodySoftDomain P, ∀ n, lo ≤ restSoftEnergy P k →
      restSoftEnergy P k ≤ hi → ‖K k n‖ ≤ B / restSoftEnergy P k)
    (hsupport : ∀ k ∈ threeBodySoftDomain P, ∀ n,
      restSoftEnergy P k ∉ Icc lo hi → K k n = 0) :
    (∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
      ENNReal.ofReal (legMeasure k * ‖K k n‖ ^ 2) ∂phaseTwo) ≤
      (ENNReal.ofReal (B^2) * phaseTwo univ) *
        (solid univ * ENNReal.ofReal (Real.log (hi / lo) / ((2 * Real.pi)^3 * 2))) := by
  let U := (restSoftEnergy P) ⁻¹' Icc lo hi
  let G (k : Space3) := ENNReal.ofReal (legMeasure k / (restSoftEnergy P k)^2)
  let b := ENNReal.ofReal (B^2) * phaseTwo univ
  have hU : MeasurableSet U := by
    have h : Measurable (restSoftEnergy P) := by unfold restSoftEnergy minkowski nullVec; fun_prop
    exact h measurableSet_Icc
  have hb : b ≠ ⊤ := by
    have : IsFiniteMeasure phaseTwo := by
      unfold phaseTwo solid
      exact Measure.smul_finite _ ENNReal.ofReal_ne_top
    unfold b
    finiteness
  calc
    _ ≤ ∫⁻ k in threeBodySoftDomain P, b * U.indicator G k := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_threeBodySoftDomain P)] with k hkd
      by_cases hk : k ∈ U
      · have hl : 0 ≤ legMeasure k := by unfold legMeasure; positivity
        have hkp : 0 < restSoftEnergy P k := hlo.trans_le hk.1
        rw [indicator_of_mem hk]
        calc
          _ ≤ ∫⁻ _ : Angle, ENNReal.ofReal (legMeasure k * (B / restSoftEnergy P k)^2) ∂phaseTwo := by
            apply lintegral_mono
            intro n
            apply ENNReal.ofReal_le_ofReal
            exact mul_le_mul_of_nonneg_left
              ((sq_le_sq₀ (norm_nonneg _) (div_nonneg hB hkp.le)).mpr (hbound k hkd n hk.1 hk.2)) hl
          _ = _ := by
            rw [lintegral_const, div_pow, show legMeasure k * (B^2 / (restSoftEnergy P k)^2) =
              B^2 * (legMeasure k / (restSoftEnergy P k)^2) by ring, ENNReal.ofReal_mul (sq_nonneg B)]
            unfold b G
            ac_rfl
      · rw [indicator_of_notMem hk, mul_zero]
        simp_rw [hsupport k hkd _ hk, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
          ENNReal.ofReal_zero, lintegral_zero, le_refl]
    _ ≤ ∫⁻ k : Space3, b * U.indicator G k := by
      have h := lintegral_mono_set (μ := (volume : Measure Space3))
        (f := fun k => b * U.indicator G k) (subset_univ (threeBodySoftDomain P))
      simpa only [Measure.restrict_univ] using h
    _ = _ := by
      rw [lintegral_const_mul' b _ hb, lintegral_indicator hU]
      exact congrArg (b * ·) (lintegral_restSoftEnergy_inv_sq P hP hlo hhi)

end QG.Scalar.Scattering
