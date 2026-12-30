import QG.Scalar.Scattering.LateTime.Groups.LateRadialSymbol
import QG.Scalar.Scattering.Radial.RadialProductFree

/-! The conserving late radial symbol acts by bounded multiplication on product L². -/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {v : X → Space3}

private def lateRadialProductSymbol (ϑ : Cutoff) (v : X → Space3) (w t : ℝ)
    (z : X × ℝ) : ℂ :=
  lateRadialSymbol ϑ w t (energyJacobian ϑ (v z.1) z.2)

private theorem measurable_lateRadialProductSymbol (ϑ : Cutoff) (hv : Measurable v)
    (w t : ℝ) : Measurable (lateRadialProductSymbol ϑ v w t) := by
  have hJ : Measurable (fun z : X × ℝ => energyJacobian ϑ (v z.1) z.2) := by
    unfold energyJacobian momentumAt massAt
    fun_prop
  unfold lateRadialProductSymbol lateRadialSymbol
  exact (continuous_radialMultiplier ϑ w).measurable.comp
    ((hJ.const_mul (-t)).div_const (2 * Real.pi))

omit [MeasurableSpace X] in
private theorem norm_lateRadialProductSymbol_le (ϑ : Cutoff) (w t : ℝ) (z : X × ℝ) :
    ‖lateRadialProductSymbol ϑ v w t z‖ ≤ radialMultiplierBound ϑ :=
  norm_radialMultiplier_le ϑ w _

private theorem memLp_lateRadialProduct (ϑ : Cutoff) (hv : Measurable v) (w t : ℝ)
    (u : RadialProductL2 μ) :
    MemLp (fun z => lateRadialProductSymbol ϑ v w t z * u z) 2
      (μ.prod (volume : Measure ℝ)) := by
  apply (Lp.memLp u).of_le_mul (c := radialMultiplierBound ϑ)
    ((measurable_lateRadialProductSymbol ϑ hv w t).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u))
  exact Eventually.of_forall fun z => by
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_lateRadialProductSymbol_le ϑ _ _ _) (norm_nonneg _)

private def lateRadialProductLinear (ϑ : Cutoff) (hv : Measurable v) (w t : ℝ) :
    RadialProductL2 μ →ₗ[ℂ] RadialProductL2 μ where
  toFun u := (memLp_lateRadialProduct ϑ hv w t u).toLp _
  map_add' u a := by
    apply Lp.ext
    filter_upwards [(memLp_lateRadialProduct ϑ hv w t (u + a)).coeFn_toLp,
      Lp.coeFn_add u a, (memLp_lateRadialProduct ϑ hv w t u).coeFn_toLp,
      (memLp_lateRadialProduct ϑ hv w t a).coeFn_toLp,
      Lp.coeFn_add ((memLp_lateRadialProduct ϑ hv w t u).toLp _)
        ((memLp_lateRadialProduct ϑ hv w t a).toLp _)] with z hsum h₁ hu ha h₂
    rw [hsum, h₁, h₂]
    simp only [Pi.add_apply, hu, ha, mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(memLp_lateRadialProduct ϑ hv w t (c • u)).coeFn_toLp,
      Lp.coeFn_smul c u, (memLp_lateRadialProduct ϑ hv w t u).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_lateRadialProduct ϑ hv w t u).toLp _)] with z hsmul h₁ hu h₂
    simp only [RingHom.id_apply]
    rw [hsmul, h₁, h₂]
    simp only [Pi.smul_apply, hu, smul_eq_mul]
    ring

private theorem lateRadialProductLinear_bound (ϑ : Cutoff) (hv : Measurable v)
    (w t : ℝ) (u : RadialProductL2 μ) :
    ‖lateRadialProductLinear ϑ hv w t u‖ ≤ radialMultiplierBound ϑ * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(memLp_lateRadialProduct ϑ hv w t u).coeFn_toLp] with z hz
  change ‖((memLp_lateRadialProduct ϑ hv w t u).toLp _) z‖ ≤ _
  rw [hz, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_lateRadialProductSymbol_le ϑ _ _ _) (norm_nonneg _)

/-- The exact late scalar symbol on the product of the spectator measure and
the Lebesgue log-mass line. -/
def lateRadialProduct (ϑ : Cutoff) (hv : Measurable v) (w t : ℝ) :
    RadialProductL2 μ →L[ℂ] RadialProductL2 μ :=
  (lateRadialProductLinear ϑ hv w t).mkContinuous (radialMultiplierBound ϑ)
    (lateRadialProductLinear_bound ϑ hv w t)

theorem lateRadialProduct_ae (ϑ : Cutoff) (hv : Measurable v) (w t : ℝ)
    (u : RadialProductL2 μ) :
    ⇑(lateRadialProduct ϑ hv w t u) =ᵐ[μ.prod (volume : Measure ℝ)]
      fun z => lateRadialSymbol ϑ w t (energyJacobian ϑ (v z.1) z.2) * u z :=
  (memLp_lateRadialProduct ϑ hv w t u).coeFn_toLp

theorem lateRadialProduct_section (ϑ : Cutoff) (hv : Measurable v) (w t : ℝ)
    (u : RadialProductL2 μ) :
    ∀ᵐ p ∂μ, ⇑(radialSection (lateRadialProduct ϑ hv w t u) p) =ᵐ[volume]
      fun x => lateRadialSymbol ϑ w t (energyJacobian ϑ (v p) x) * radialSection u p x := by
  filter_upwards [ae_radialSection_coe (Lp.memLp (lateRadialProduct ϑ hv w t u)),
    ae_radialSection_coe (Lp.memLp u),
    Measure.ae_ae_eq_curry_of_prod (lateRadialProduct_ae ϑ hv w t u)] with p ho hi hmul
  filter_upwards [ho, hi, hmul] with x h₁ h₂ h₃
  rw [h₁, h₂]
  exact h₃

theorem lateRadialProduct_bound (ϑ : Cutoff) (hv : Measurable v) (w t : ℝ) :
    ‖lateRadialProduct (μ := μ) ϑ hv w t‖ ≤ radialMultiplierBound ϑ :=
  ContinuousLinearMap.opNorm_le_bound _ (radialMultiplierBound_nonneg ϑ)
    (lateRadialProductLinear_bound ϑ hv w t)

private theorem star_lateRadialSymbol (ϑ : Cutoff) (w t r : ℝ) :
    star (lateRadialSymbol ϑ w t r) = -lateRadialSymbol ϑ w t r := by
  rw [lateRadialSymbol, radialMultiplier_eq_sine]
  simp

/-- The purely imaginary Fourier symbol gives a skew-adjoint product operator. -/
theorem lateRadialProduct_adjoint (ϑ : Cutoff) (hv : Measurable v) (w t : ℝ) :
    (lateRadialProduct (μ := μ) ϑ hv w t).adjoint = -lateRadialProduct ϑ hv w t := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro a b
  rw [neg_apply, inner_neg_left, L2.inner_def, L2.inner_def,
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards [lateRadialProduct_ae ϑ hv w t a, lateRadialProduct_ae ϑ hv w t b]
    with z ha hb
  rw [ha, hb, RCLike.inner_apply, RCLike.inner_apply]
  simp only [starRingEnd_apply, star_mul, star_lateRadialSymbol]
  ring

end QG.Scalar.Scattering
