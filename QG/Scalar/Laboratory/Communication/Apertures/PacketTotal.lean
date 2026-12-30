import QG.Canonical.RadialDelay
import QG.ScalarModel.LabFrame

/-! Uniqueness of integrable scalar functions tested by the position characters. -/

noncomputable section

open MeasureTheory WithLp
open scoped FourierTransform InnerProductSpace SchwartzMap

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab
open QG.Canonical.RadialDelay (Position)
open private toShell toShell_preserving from QG.Canonical.RadialDelay

set_option autoImplicit false

private theorem ae_zero_of_fourier_zero
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {f : V → ℂ} (hf : Integrable f)
    (hFourier : 𝓕 f = 0) : f =ᵐ[volume] 0 := by
  let hLp := memLp_one_iff_integrable.mpr hf
  let u := hLp.toLp f
  let D := Lp.toTemperedDistributionCLM ℂ (volume : Measure V) 1
  have hD : 𝓕 (D u) = 0 := by
    ext g
    rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistribution_apply, SchwartzMap.fourier_coe]
    calc
      _ = ∫ v : V, (𝓕 (g : V → ℂ)) v • f v := by
        apply integral_congr_ae
        filter_upwards [hLp.coeFn_toLp] with v hv
        rw [show u v = f v from hv]
      _ = ∫ v : V, f v • (𝓕 (g : V → ℂ)) v := by
        simp only [smul_eq_mul, mul_comm]
      _ = ∫ v : V, (𝓕 f) v • g v := by
        symm
        simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
          (L := innerₗ V) Real.continuous_fourierChar continuous_inner hf g.integrable
      _ = 0 := by simp [hFourier]
  have hZero : D u = 0 := by
    simpa using congrArg (fun T : 𝓢'(V, ℂ) => (𝓕⁻ T : 𝓢'(V, ℂ))) hD
  have hu : u = 0 :=
    LinearMap.ker_eq_bot'.mp Lp.ker_toTemperedDistributionCLM_eq_bot u hZero
  exact hLp.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hu)

private def packetCoordinates : Position 40 ≃ᵐ Forty :=
  (MeasurableEquiv.toLp 2 ((Fin 40 × Axis) → ℝ)).symm.trans
    ((MeasurableEquiv.curry (Fin 40) Axis ℝ).trans
      (MeasurableEquiv.piCongrRight fun _ : Fin 40 => MeasurableEquiv.toLp 2 (Axis → ℝ)))

private theorem packetCoordinates_preserving : MeasurePreserving packetCoordinates :=
  toShell_preserving 40

private theorem packetCoordinates_inner (w z : Position 40) :
    (∑ i, ⟪packetCoordinates w i, packetCoordinates z i⟫_ℝ) = ⟪w, z⟫_ℝ := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type]
  rfl

/-- The forty position characters determine every integrable complex density
with respect to the product Lebesgue measure. -/
theorem ae_zero_of_packet_characters {f : Forty → ℂ} (hf : Integrable f)
    (h : ∀ p : Forty, (∫ X : Forty, cis (-(∑ i, ⟪p i, X i⟫_ℝ)) * f X) = 0) :
    f =ᵐ[volume] 0 := by
  have hf' : Integrable (f ∘ packetCoordinates) :=
    packetCoordinates_preserving.integrable_comp_of_integrable hf
  have hFourier : 𝓕 (f ∘ packetCoordinates) = 0 := by
    funext w
    rw [Real.fourier_eq']
    let p : Forty := packetCoordinates ((2 * Real.pi) • w)
    have hphase (z : Position 40) :
        cis (-(∑ i, ⟪p i, packetCoordinates z i⟫_ℝ)) =
          Complex.exp ((↑(-2 * Real.pi * ⟪z, w⟫_ℝ)) * Complex.I) := by
      rw [show p = packetCoordinates ((2 * Real.pi) • w) from rfl, packetCoordinates_inner,
        real_inner_smul_left, real_inner_comm w z, cis, mul_comm Complex.I]
      simp only [neg_mul]
    change (∫ z : Position 40, Complex.exp ((↑(-2 * Real.pi * ⟪z, w⟫_ℝ)) *
      Complex.I) * f (packetCoordinates z)) = 0
    simp_rw [← hphase]
    exact (packetCoordinates_preserving.integral_comp packetCoordinates.measurableEmbedding
      (fun X => cis (-(∑ i, ⟪p i, X i⟫_ℝ)) * f X)).trans (h p)
  have hZero := ae_zero_of_fourier_zero hf' hFourier
  have hBack := (packetCoordinates_preserving.symm packetCoordinates).quasiMeasurePreserving.ae hZero
  filter_upwards [hBack] with X hX
  simpa only [Function.comp_apply, MeasurableEquiv.apply_symm_apply, Pi.zero_apply] using hX

end QG.Scalar.Measurements.Laboratory
