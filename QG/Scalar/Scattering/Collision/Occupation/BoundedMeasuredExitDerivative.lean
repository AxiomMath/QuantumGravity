import QG.Scalar.Scattering.Collision.Occupation.PhysicalBareExitDerivatives
import Mathlib.Analysis.Calculus.MeanValue

/-! L² differentiation from local pointwise derivative bounds. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering

open private boundedRestKernelColumn_ae from QG.Scalar.Scattering.Collision.Occupation.PhysicalBareExitDerivatives

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]

omit [MeasurableSpace.CountablyGenerated Y] in
private theorem measurable_sq_norm {K : X × Y → ℂ} (hK : Measurable K) :
    Measurable (fun z => ‖K z‖ ^ 2) := hK.norm.pow_const 2

theorem norm_boundedRestKernelColumn_sq (K : X × Y → ℂ) (hK : Measurable K)
    {C : ℝ} (hC : ∀ z, ‖K z‖ ≤ C) :
    ‖boundedRestKernelColumn (μ := μ) (ν := ν) hK hC‖ ^ 2 =
      ∫ z, ‖K z‖ ^ 2 ∂(μ.prod ν) := by
  apply norm_restColumn_sq_eq_integral
  · exact (integrable_const (C^2)).mono' (measurable_sq_norm hK).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hC z) 2)
  · exact boundedRestKernelColumn_ae hK hC

theorem norm_boundedRestKernelColumn_le (K : X × Y → ℂ) (hK : Measurable K)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ z, ‖K z‖ ≤ C) :
    ‖boundedRestKernelColumn (μ := μ) (ν := ν) hK hC‖ ≤
      (Real.sqrt (μ.real univ) * Real.sqrt (ν.real univ)) * C := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_boundedRestKernelColumn_sq]
  calc
    _ ≤ ∫ _ : X × Y, C^2 ∂(μ.prod ν) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _) ?_
      exact ae_of_all _ fun z => pow_le_pow_left₀ (norm_nonneg _) (hC z) 2
    _ = _ := by
      rw [integral_const, smul_eq_mul, mul_pow, mul_pow, Real.sq_sqrt (show 0 ≤ μ.real univ from ENNReal.toReal_nonneg),
        Real.sq_sqrt (show 0 ≤ ν.real univ from ENNReal.toReal_nonneg), Measure.real, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
      rfl

/-- A uniform pointwise bound for the actual derivatives on a small interval
gives the needed local (L^2) domination. The derivative column is then
the one formed from the exact derivative kernel. -/
theorem hasDerivAt_measuredRestColumn_of_local_norm
    {g : ℝ → Lp (Lp ℂ 2 ν) 2 μ} {K J : ℝ → X × Y → ℂ} {l x r C : ℝ}
    (hx : x ∈ Ioo l r) (hK : ∀ y, Measurable (K y)) (hJ : Measurable (J x))
    (hg : ∀ᶠ y in 𝓝 x, ∀ᵐ u ∂μ, ∀ᵐ v ∂ν, g y u v = K y (u,v))
    (hC : ∀ y ∈ Ioo l r, ∀ z, ‖J y z‖ ≤ C)
    (hD : ∀ y ∈ Ioo l r, ∀ z, HasDerivAt (fun t => K t z) (J y z) y) :
    HasDerivAt g (boundedRestKernelColumn hJ (hC x hx)) x := by
  apply hasDerivAt_restColumn_of_entry (K := K) (J := J x) (B := fun _ => C+C)
    hK hJ hg (boundedRestKernelColumn_ae _ _) (integrable_const _) _ (ae_of_all _ (hD x hx))
  have hn : Ioo l r ∈ 𝓝[≠] x := mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx.1 hx.2)
  filter_upwards [hn] with y hy
  apply ae_of_all
  intro z
  have hMV : ‖K y z - K x z‖ ≤ C * ‖y-x‖ :=
    (convex_Ioo l r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => K t z) (f' := fun t => J t z)
      (fun t ht => (hD t ht z).hasDerivWithinAt) (fun t ht => hC t ht z) hx hy
  have hSlope : ‖slope (fun t => K t z) x y‖ ≤ C := by
    by_cases hxy : y = x
    · subst y
      simpa using (norm_nonneg (J x z)).trans (hC x hx z)
    have hpos : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    rw [slope_def_module,norm_smul,norm_inv,inv_mul_le_iff₀ hpos]
    simpa only [mul_comm] using hMV
  exact (norm_sub_le _ _).trans (add_le_add hSlope (hC x hx z))

end QG.Scalar.Scattering
