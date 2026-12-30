import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.WaveLineTransport
import QG.Scalar.Scattering.Delay.DelayFourierLp

/-! The unitary angular-frequency Fourier transform and its inverse
on the original radial Lebesgue space. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Scalar.Scattering
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace QG.Scalar.Microscopic

open private inverseFourier_Bplus from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalSpeedCut

private theorem forwardFourier_ae (u : LineL2) (hu : Integrable (⇑u)) :
    ((𝓕 u : LineL2) : ℝ → ℂ) =ᵐ[volume] 𝓕 (⇑u : ℝ → ℂ) := by
  have hcont : Continuous (𝓕 (⇑u : ℝ → ℂ)) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hu)]
    exact BoundedContinuousFunction.continuous _
  symm
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp (𝓕 u)).locallyIntegrable (by norm_num))
  intro g hg hgc
  let G := (hgc.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  change (∫ x, G x • 𝓕 (⇑u : ℝ → ℂ) x) = ∫ x, G x • (𝓕 u) x
  have hflip : (innerₗ ℝ).flip = innerₗ ℝ :=
    LinearMap.ext fun x => LinearMap.ext fun y => real_inner_comm x y
  have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ ℝ) (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner G.integrable hu
  rw [hflip] at hswap
  have hdist := congrArg (fun T : TemperedDistribution ℝ ℂ => T G)
    (Lp.fourier_toTemperedDistribution_eq u)
  have ht : (∫ x, 𝓕 (⇑G : ℝ → ℂ) x • u x) = ∫ x, G x • (𝓕 u) x := by
    simpa only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
      SchwartzMap.fourier_coe] using hdist
  exact hswap.symm.trans ht

private abbrev angularScale : ℝ := 2 * Real.pi
private theorem angularScale_pos : 0 < angularScale := by unfold angularScale; positivity

/-- Unitary with the positive phase and angular-frequency normalization. -/
def angularLineAnalysis : Unitary lineHilbert lineHilbert :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm.trans (lineDilation (inv_pos.mpr angularScale_pos))

theorem angularLineAnalysis_Bplus (u : LineL2) (hu : Integrable (⇑u)) :
    angularLineAnalysis u =ᵐ[volume] Driven.Bplus u := by
  let a := angularScale
  have ha : 0 < a := angularScale_pos
  let z : LineL2 := 𝓕⁻ u
  have hz : (z : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ (u : ℝ → ℂ) := by
    simpa only [Lp.toLp_coeFn, z] using fourierInv_Lp_ae hu (Lp.memLp u)
  filter_upwards [lineDilation_ae (inv_pos.mpr ha) z,
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero ha.ne')).ae hz]
    with t ht hFourier
  change lineDilation (inv_pos.mpr ha) z t = _
  change z (a⁻¹ * t) = _ at hFourier
  simp only [smul_eq_mul] at hFourier
  rw [ht, hFourier, inverseFourier_Bplus, show 2 * Real.pi = a from rfl,
    mul_inv_cancel_left₀ ha.ne', Real.sqrt_inv, Complex.ofReal_inv, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'), one_mul]

private theorem synthesis_scaled_integral (f : Wave) (k : ℝ) :
    𝓕 (fun t => (Real.sqrt angularScale : ℂ) * f (angularScale * t)) k =
      (∫ t, cis (-k * t) * f t) / Real.sqrt angularScale := by
  let c := angularScale
  have hc : 0 < c := angularScale_pos
  let F := fun t => cis (-k * t) * f t
  calc
    _ = (Real.sqrt c : ℂ) * ∫ t, F (c • t) := by
      rw [← integral_const_mul, Real.fourier_real_eq_integral_exp_smul]
      apply integral_congr_ae
      refine ae_of_all _ fun t => ?_
      simp only [smul_eq_mul, F, cis]
      rw [mul_left_comm (Complex.exp _) (Real.sqrt c : ℂ)]
      congr 3
      dsimp only [c, angularScale]
      push_cast
      ring
    _ = _ := by
      rw [Measure.integral_comp_smul_of_nonneg volume F c (hR := hc.le), Module.finrank_self,
        pow_one, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
      have hcoef : Real.sqrt c * c⁻¹ = (Real.sqrt c)⁻¹ := by
        field_simp [hc.ne', (Real.sqrt_pos.mpr hc).ne']
        exact Real.sq_sqrt hc.le
      rw [hcoef, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

/-- Exact synthesis kernel for integrable square-integrable time data. -/
theorem angularLineAnalysis_symm_integral (u : LineL2) (hu : Integrable (⇑u)) :
    angularLineAnalysis.symm u =ᵐ[volume]
      fun k => (∫ t, cis (-k * t) * u t) / Real.sqrt angularScale := by
  let D := lineDilation (inv_pos.mpr angularScale_pos)
  let z := D.symm u
  let f : Wave := fun t => (Real.sqrt angularScale : ℂ) * u (angularScale * t)
  have hz : (z : ℝ → ℂ) =ᵐ[volume] f := by
    simpa only [D, z, f, inv_inv] using lineDilation_symm_ae (inv_pos.mpr angularScale_pos) u
  have hf : Integrable f := (hu.comp_smul angularScale_pos.ne').const_mul _
  change ((𝓕 z : LineL2) : ℝ → ℂ) =ᵐ[volume] _
  refine (forwardFourier_ae z (hf.congr hz.symm)).trans (ae_of_all _ fun k => ?_)
  rw [Real.fourier_congr_ae hz k, synthesis_scaled_integral]

end QG.Scalar.Microscopic
