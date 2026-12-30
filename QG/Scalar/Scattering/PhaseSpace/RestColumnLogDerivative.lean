import QG.Scalar.Scattering.Collision.Occupation.MarkedRestColumnNarrow
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Differentiation of measured scalar kernels in the nested rest-column norm. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering

open private L2_norm_sq_integral from QG.Scalar.Scattering.Collision.Occupation.MarkedRestColumnNarrow

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- The column norm is the kernel norm on the original product measure. -/
theorem norm_restColumn_sq_eq_integral
    (g : Lp (Lp ℂ 2 ν) 2 μ) (F : X × Y → ℂ)
    (hF : Integrable (fun z => ‖F z‖ ^ 2) (μ.prod ν))
    (hg : ∀ᵐ u ∂μ, ∀ᵐ v ∂ν, g u v = F (u,v)) :
    ‖g‖ ^ 2 = ∫ z, ‖F z‖ ^ 2 ∂(μ.prod ν) := by
  rw [L2_norm_sq_integral, integral_prod _ hF]
  apply integral_congr_ae
  filter_upwards [hg] with u hu
  rw [L2_norm_sq_integral]
  exact integral_congr_ae (hu.mono fun _ hv => congrArg (fun z : ℂ => ‖z‖ ^ 2) hv)

/-- A dominated derivative on the measured entry kernel differentiates the
actual nested L² column. The bound is local in the logarithmic parameter
and its square is integrated against the original angular and rest measures. -/
theorem hasDerivAt_restColumn_of_entry
    {g : ℝ → Lp (Lp ℂ 2 ν) 2 μ} {G : Lp (Lp ℂ 2 ν) 2 μ}
    {K : ℝ → X × Y → ℂ} {J : X × Y → ℂ} {x : ℝ} {B : X × Y → ℝ}
    (hK : ∀ y, Measurable (K y)) (hJ : Measurable J)
    (hg : ∀ᶠ y in 𝓝 x, ∀ᵐ u ∂μ, ∀ᵐ v ∂ν, g y u v = K y (u,v))
    (hG : ∀ᵐ u ∂μ, ∀ᵐ v ∂ν, G u v = J (u,v))
    (hB : Integrable (fun z => B z ^ 2) (μ.prod ν))
    (hbound : ∀ᶠ y in 𝓝[≠] x, ∀ᵐ z ∂(μ.prod ν),
      ‖slope (fun t => K t z) x y - J z‖ ≤ B z)
    (hderiv : ∀ᵐ z ∂(μ.prod ν), HasDerivAt (fun y => K y z) (J z) x) :
    HasDerivAt g G x := by
  let F (y : ℝ) (z : X × Y) := slope (fun t => K t z) x y - J z
  have hFm (y : ℝ) : Measurable (F y) := by
    simp only [F, slope_def_module]
    exact (((hK y).sub (hK x)).const_smul _).sub hJ
  have hnorm : ∀ᶠ y in 𝓝[≠] x,
      ‖slope g x y - G‖ ^ 2 = ∫ z, ‖F y z‖ ^ 2 ∂(μ.prod ν) := by
    filter_upwards [hg.filter_mono nhdsWithin_le_nhds, hbound] with y hy hby
    apply norm_restColumn_sq_eq_integral
    · refine hB.mono' ((hFm y).norm.pow_const 2).aestronglyMeasurable ?_
      filter_upwards [hby] with z hz
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hz 2
    · have hx := hg.self_of_nhds
      simp only [slope_def_module]
      filter_upwards [Lp.coeFn_sub ((y-x)⁻¹ • (g y - g x)) G,
        Lp.coeFn_smul (y-x)⁻¹ (g y - g x), Lp.coeFn_sub (g y) (g x),
        hy, hx, hG] with u h₁ h₂ h₃ hyu hxu hGu
      simp only [h₁, h₂, h₃, Pi.sub_apply, Pi.smul_apply]
      filter_upwards [Lp.coeFn_sub ((y-x)⁻¹ • (g y u - g x u)) (G u),
        Lp.coeFn_smul (y-x)⁻¹ (g y u - g x u), Lp.coeFn_sub (g y u) (g x u),
        hyu, hxu, hGu] with v h₁' h₂' h₃' hyv hxv hGv
      simp only [F, slope_def_module, h₁', h₂', h₃', Pi.sub_apply, Pi.smul_apply, hyv, hxv, hGv]
  have hlim : Tendsto (fun y => ∫ z, ‖F y z‖ ^ 2 ∂(μ.prod ν)) (𝓝[≠] x) (𝓝 0) := by
    rw [← integral_zero (μ := μ.prod ν) (G := ℝ)]
    apply tendsto_integral_filter_of_dominated_convergence (fun z => B z ^ 2)
    · exact Eventually.of_forall fun y => ((hFm y).norm.pow_const 2).aestronglyMeasurable
    · filter_upwards [hbound] with y hy
      filter_upwards [hy] with z hz
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hz 2
    · exact hB
    · filter_upwards [hderiv] with z hz
      simpa only [F, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
        ((hz.tendsto_slope.sub (tendsto_const_nhds (x := J z))).norm.pow 2)
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs := hlim.congr' (hnorm.mono fun _ h => h.symm)
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hs

end QG.Scalar.Scattering
