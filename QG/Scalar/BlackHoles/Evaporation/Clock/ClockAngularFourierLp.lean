import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.RecoilTransform
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockRecoilAge

/-! Angular-frequency Fourier transforms on real Euclidean coordinates,
with the original Hilbert coefficients. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace QG.Scalar.Evaporation.ClockAngularFourierLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Hilbert}

private abbrev Space (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (H : Hilbert) : Type _ :=
  Lp H.E 2 (volume : Measure E)

private abbrev a : ℝ := (2 * Real.pi)⁻¹
private theorem a_pos : 0 < a := by unfold a; positivity

private theorem norm_sq (v : Space E H) : ‖v‖ ^ 2 = ∫ q, ‖v q‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  exact integral_congr_ae (ae_of_all _ fun q => (norm_sq_eq_re_inner (𝕜 := ℂ) (v q)).symm)

private def halfDensity (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (b : ℝ) : ℝ :=
  Real.sqrt (b ^ Module.finrank ℝ E)

private def dilatedValue (b : ℝ) (u : Space E H) (q : E) : H.E :=
  halfDensity E b • u (b • q)

private theorem dilated_memLp {b : ℝ} (hb : 0 < b) (u : Space E H) :
    MemLp (dilatedValue b u) 2 volume := by
  have h := Lp.memLp u
  have hM := (h.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_smul volume hb.ne')).const_smul (halfDensity E b)
  apply (memLp_two_iff_integrable_sq_norm hM).mpr
  change Integrable (fun x => ‖halfDensity E b • u (b • x)‖ ^ 2)
  have hI := (h.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).comp_smul hb.ne'
  have hD : 0 ≤ halfDensity E b := Real.sqrt_nonneg _
  simpa only [norm_smul, Real.norm_of_nonneg hD,
    mul_pow] using hI.const_mul (halfDensity E b ^ 2)

private def dilate {b : ℝ} (hb : 0 < b) (u : Space E H) : Space E H :=
  (dilated_memLp hb u).toLp _

private theorem dilate_ae {b : ℝ} (hb : 0 < b) (u : Space E H) :
    dilate hb u =ᵐ[volume] dilatedValue b u :=
  (dilated_memLp hb u).coeFn_toLp

private def dilationMap {b : ℝ} (hb : 0 < b) : Space E H →ₗᵢ[ℂ] Space E H where
  toFun := dilate hb
  map_add' u v := by
    apply Lp.ext
    have h := (Measure.quasiMeasurePreserving_smul (volume : Measure E) hb.ne').ae
      (Lp.coeFn_add u v)
    filter_upwards [dilate_ae hb (u + v), dilate_ae hb u, dilate_ae hb v,
      Lp.coeFn_add (dilate hb u) (dilate hb v), h] with q h₁ h₂ h₃ h₄ h₅
    change dilate hb (u+v) q = (dilate hb u + dilate hb v) q
    rw [h₁, h₄, Pi.add_apply, h₂, h₃]
    simp only [dilatedValue, h₅, Pi.add_apply, smul_add]
  map_smul' z u := by
    apply Lp.ext
    have h := (Measure.quasiMeasurePreserving_smul (volume : Measure E) hb.ne').ae
      (Lp.coeFn_smul z u)
    filter_upwards [dilate_ae hb (z • u), dilate_ae hb u,
      Lp.coeFn_smul z (dilate hb u), h] with q h₁ h₂ h₃ h₄
    change dilate hb (z • u) q = (z • dilate hb u) q
    rw [h₁, h₃, Pi.smul_apply, h₂]
    simp only [dilatedValue, h₄, Pi.smul_apply, smul_comm z]
  norm_map' u := by
    change ‖dilate hb u‖ = ‖u‖
    have h : ‖dilate hb u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq, norm_sq]
      calc
        _ = ∫ q, ‖dilatedValue b u q‖ ^ 2 :=
          integral_congr_ae ((dilate_ae hb u).mono fun _ hq => congrArg (fun z : H.E => ‖z‖ ^ 2) hq)
        _ = _ := by
          have hD : halfDensity E b ^ 2 = b ^ Module.finrank ℝ E :=
            Real.sq_sqrt (pow_nonneg hb.le _)
          have hN : 0 ≤ halfDensity E b := Real.sqrt_nonneg _
          simp only [dilatedValue, norm_smul, Real.norm_of_nonneg hN, mul_pow, hD, integral_const_mul]
          rw [Measure.integral_comp_smul_of_nonneg volume (fun q => ‖u q‖ ^ 2) b (hR := hb.le),
            smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hb.ne'), one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private theorem dilate_inv {b : ℝ} (hb : 0 < b) (u : Space E H) :
    dilate hb (dilate (inv_pos.mpr hb) u) = u := by
  let hi := inv_pos.mpr hb
  apply Lp.ext
  have h := (Measure.quasiMeasurePreserving_smul (volume : Measure E) hb.ne').ae (dilate_ae hi u)
  filter_upwards [dilate_ae hb (dilate hi u), h] with q hq h'
  change dilate hb (dilate hi u) q = u q
  rw [hq]
  unfold dilatedValue at h' ⊢
  rw [h', smul_smul b⁻¹ b, inv_mul_cancel₀ hb.ne', one_smul, smul_smul]
  have h : halfDensity E b * halfDensity E b⁻¹ = 1 := by
    unfold halfDensity
    rw [← Real.sqrt_mul (pow_nonneg hb.le _), ← mul_pow, mul_inv_cancel₀ hb.ne', one_pow,
      Real.sqrt_one]
  rw [h, one_smul]

private def dilation {b : ℝ} (hb : 0 < b) : Space E H ≃ₗᵢ[ℂ] Space E H :=
  LinearIsometryEquiv.ofSurjective (dilationMap hb) fun u =>
    ⟨dilate (inv_pos.mpr hb) u, dilate_inv hb u⟩

private theorem dilation_symm {b : ℝ} (hb : 0 < b) (u : Space E H) :
    (dilation hb).symm u = dilate (inv_pos.mpr hb) u :=
  (LinearIsometryEquiv.symm_apply_eq _).2 (dilate_inv hb u).symm

/-- The unitary angular-frequency Fourier transform on the indicated
Euclidean coordinate, with the full original Hilbert value space. -/
def angular : Space E H ≃ₗᵢ[ℂ] Space E H :=
  (Lp.fourierTransformₗᵢ E H.E).trans (dilation a_pos)

private theorem fourier_ae (u : Space E H) (hu : Integrable (⇑u)) :
    ((𝓕 u : Space E H) : E → H.E) =ᵐ[volume] 𝓕 (⇑u : E → H.E) := by
  have hcont : Continuous (𝓕 (⇑u : E → H.E)) := by
    have he : (Real.Lp.fourierTransform (memLp_one_iff_integrable.mpr hu).toLp :
        E → H.E) = 𝓕 (⇑u : E → H.E) := Real.fourierTransform_toLp _
    rw [← he]
    exact BoundedContinuousFunction.continuous _
  symm
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp (𝓕 u)).locallyIntegrable (by norm_num))
  intro g hg hgc
  let G := (hgc.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  change (∫ x, G x • 𝓕 (⇑u : E → H.E) x) = ∫ x, G x • (𝓕 u) x
  have hflip : (innerₗ E).flip = innerₗ E := by ext x y; exact real_inner_comm x y
  have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ E) (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner G.integrable hu
  rw [hflip] at hswap
  have hdist := congrArg (fun T : TemperedDistribution E H.E => T G)
    (Lp.fourier_toTemperedDistribution_eq u)
  have ht : (∫ x, 𝓕 (⇑G : E → ℂ) x • u x) = ∫ x, G x • (𝓕 u) x := by
    simpa only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
      SchwartzMap.fourier_coe] using hdist
  exact hswap.symm.trans ht

/-- Kernel of the angular-frequency transform on an integrable
representative. The Lebesgue normalization is fixed by its dimension. -/
theorem angular_ae (u : Space E H) (hu : Integrable (⇑u)) :
    ∀ᵐ q ∂volume, angular u q =
      halfDensity E a • ∫ p, cis (-⟪q, p⟫_ℝ) • u p := by
  have h := (Measure.quasiMeasurePreserving_smul (volume : Measure E) a_pos.ne').ae (fourier_ae u hu)
  filter_upwards [dilate_ae a_pos (𝓕 u), h] with q hq h'
  change dilate a_pos (𝓕 u) q = _
  rw [hq]
  unfold dilatedValue
  rw [h', Real.fourier_eq']
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  simp only [real_inner_smul_right, ← mul_assoc, cis]
  have hA : -2 * Real.pi * a = -1 := by unfold a; field_simp [Real.pi_ne_zero]
  rw [hA, neg_one_mul, real_inner_comm, mul_comm Complex.I]

private theorem fourierInv_ae (u : Space E H) (hu : Integrable (⇑u)) :
    ((𝓕⁻ u : Space E H) : E → H.E) =ᵐ[volume] 𝓕⁻ (⇑u : E → H.E) := by
  have hcont : Continuous (𝓕⁻ (⇑u : E → H.E)) := by
    have he : (Real.Lp.fourierTransformInv (memLp_one_iff_integrable.mpr hu).toLp :
        E → H.E) = 𝓕⁻ (⇑u : E → H.E) := Real.Lp.fourierTransformInv_toLp _
    rw [← he]
    exact BoundedContinuousFunction.continuous _
  symm
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp (𝓕⁻ u)).locallyIntegrable (by norm_num))
  intro g hg hgc
  let G := (hgc.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  change (∫ x, G x • 𝓕⁻ (⇑u : E → H.E) x) = ∫ x, G x • (𝓕⁻ u) x
  have hflip : (-(innerₗ E)).flip = -(innerₗ E) := by
    ext x y
    simp only [LinearMap.flip_apply, LinearMap.neg_apply, innerₗ_apply_apply, real_inner_comm]
  have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := -(innerₗ E)) (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner.neg G.integrable hu
  rw [hflip] at hswap
  have hdist := congrArg (fun T : TemperedDistribution E H.E => T G)
    (Lp.fourierInv_toTemperedDistribution_eq u)
  have ht : (∫ x, 𝓕⁻ (⇑G : E → ℂ) x • u x) = ∫ x, G x • (𝓕⁻ u) x := by
    simpa only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
      SchwartzMap.fourierInv_coe] using hdist
  exact hswap.symm.trans ht

/-- On the integrable radial fibre the adjoint is the original
positive-sign transform, with the same angular-frequency units. -/
theorem angular_symm_real_ae (u : Space ℝ H) (hu : Integrable (⇑u)) :
    (angular.symm u : Space ℝ H) =ᵐ[volume] TerminalSpectatorTail.transform (⇑u) := by
  let b := a⁻¹
  have hb : 0 < b := inv_pos.mpr a_pos
  have hB : b = 2 * Real.pi := inv_inv _
  have hD : halfDensity ℝ b = Real.sqrt b := by
    rw [halfDensity, Module.finrank_self, pow_one]
  let v := dilate hb u
  have hvRep : v =ᵐ[volume] fun k : ℝ => Real.sqrt b • u (b*k) := by
    filter_upwards [dilate_ae hb u] with k hk
    change dilate hb u k = _
    rw [hk]
    change halfDensity ℝ b • u (b • k) = _
    rw [hD, smul_eq_mul]
  have hv : Integrable (⇑v) := ((hu.comp_smul hb.ne').smul (Real.sqrt b)).congr hvRep.symm
  have hU : (angular.symm u : Space ℝ H) = 𝓕⁻ v := by
    change (Lp.fourierTransformₗᵢ ℝ H.E).symm ((dilation a_pos).symm u) = _
    rw [dilation_symm]
    rfl
  rw [hU]
  filter_upwards [fourierInv_ae v hv] with t ht
  rw [ht, Real.fourierInv_eq']
  let g (η : ℝ) := cis (t*η) • u η
  have hPhase (η : ℝ) : Complex.exp ((2 * Real.pi * ⟪η, t⟫_ℝ : ℝ) * Complex.I) =
      cis (t*(b*η)) := by
    rw [hB, cis, Real.inner_apply, mul_comm Complex.I]
    congr 2
    ring
  have hInt : (∫ k, Complex.exp ((2 * Real.pi * ⟪k, t⟫_ℝ : ℝ) * Complex.I) • v k) =
      ∫ k, Real.sqrt b • g (b*k) := by
    apply integral_congr_ae
    filter_upwards [hvRep] with k hk
    rw [hk, hPhase, smul_comm]
  rw [hInt, integral_smul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hb), smul_smul]
  have hScalar : Real.sqrt b * b⁻¹ = (Real.sqrt b)⁻¹ := by
    field_simp [hb.ne', (Real.sqrt_pos.mpr hb).ne']
    exact Real.sq_sqrt hb.le
  rw [hScalar, hB]
  rfl

end QG.Scalar.Evaporation.ClockAngularFourierLp
