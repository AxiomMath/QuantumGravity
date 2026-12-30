import Mathlib.Analysis.Fourier.LpSpace

/-! Agreement of the inverse Fourier integral and the isometry on the
intersection of Lebesgue L¹ and L². -/

noncomputable section

open MeasureTheory Filter
open scoped FourierTransform SchwartzMap InnerProductSpace ContDiff

namespace QG.Scalar.Scattering

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private theorem integral_mul_fourierInv_flip {f g : V → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    (∫ x, (𝓕⁻ f) x * g x) = ∫ x, f x * (𝓕⁻ g) x := by
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (L := -innerₗ V) (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar
    (continuous_inner.neg : Continuous fun p : V × V => -⟪p.1, p.2⟫_ℝ) hf hg
  have he : (-innerₗ V).flip = -innerₗ V := by
    ext x y
    simp [real_inner_comm]
  rw [he] at h
  exact h

/-- The classical inverse Fourier function is a representative of the
inverse Fourier isometry on an integrable square-integrable input. -/
theorem fourierInv_Lp_ae {f : V → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    ((𝓕⁻ h₂.toLp : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume] 𝓕⁻ f := by
  have hcont : Continuous (𝓕⁻ f) := by
    have hB := (Real.Lp.fourierTransformInv (memLp_one_iff_integrable.mpr h₁).toLp).continuous
    simpa only [Real.Lp.fourierTransformInv_toLp] using hB
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    hcont.locallyIntegrable
  intro g hg hs
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let s := hc.toSchwartzMap hd
  calc
    _ = Lp.toTemperedDistribution (𝓕⁻ h₂.toLp : Lp ℂ 2 (volume : Measure V)) s := by simp [s, Complex.real_smul]
    _ = Lp.toTemperedDistribution h₂.toLp (𝓕⁻ s) := by
      rw [← Lp.fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply]
    _ = ∫ x, f x * (𝓕⁻ (s : V → ℂ)) x := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      rw [hx, smul_eq_mul, SchwartzMap.fourierInv_coe, mul_comm]
    _ = _ := by
      rw [← integral_mul_fourierInv_flip h₁ s.integrable]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp [s, Complex.real_smul, mul_comm]

end


end QG.Scalar.Scattering
