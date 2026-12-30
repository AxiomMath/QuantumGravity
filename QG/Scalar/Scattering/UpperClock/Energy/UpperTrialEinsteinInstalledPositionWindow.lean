import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledCenterHessian
import QG.Scalar.Geometry.Dirichlet.Buffers

/-! The exact screened Fourier factorization for the differentiated position windows. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Records (rotorSpatialInverse)
open private weakHilbert from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private weakHilbert_mem from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPullback
open private weakHilbert_injective from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinLocalizationAdjoint
open private taper_abs weakHilbert_coordinates localInput_integrable localizedWave_congr_ae fibreScreen_inner
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private waveCoord waveCoord_ae from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinLocalFourier
open private trialLocalInputTaper from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalHilbert
open private trialScreenProject from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalScreenNorm
open private taperedPosition_adjoint from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinScreenedMultiplier
open private phaseVectorL2_ae phaseVectorIso from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPosition
open private pack phaseRealMul phaseRealMul_adjoint phaseRealMul_ae
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeightTransport
open private freeSpace_screen from QG.Scalar.Geometry.Dirichlet.PhaseRiesz

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

private local instance : NormedAddCommGroup (Space3 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Space3 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (Space3 →L[ℝ] Space3 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Space3 →L[ℝ] Space3 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

private abbrev V := PiLp 2 (fun _ : Component => ℂ)

/-- The installed localizer's factorization uses only its pointwise weak
representatives. It applies to each literal differentiated kernel. -/
private theorem localizedWave_factor {g θ θ' : Space3 → ℝ} {R : ℝ}
    (hg : Measurable g) (hG : ∀ y : Space3, |g y| ≤ 1) (hgi : Integrable g)
    (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1)
    (b : Space3) {B : ℝ} (hf : trialEinsteinMultiplierBound (fun z => g (z-b)) B)
    {y : Amp} (hy : X 2 y) (hy' : X 2 (trialLocalizedWave g θ θ' b y)) :
    weakHilbert (trialStrongPoint hy') = hilbertFreeSpace.starProjection
      ((trialEinsteinTaperedPosition hθ' (taper_abs hθ'₁)).adjoint
        (trialEinsteinCenterMultiply (fun z => g (z-b))
          (trialEinsteinTaperedPosition hθ (taper_abs hθ₁) (weakHilbert (trialStrongPoint hy))))) := by
  let f (z : Space3) := g (z-b)
  let p := weakHilbert (trialStrongPoint hy)
  let w := trialEinsteinCenterMultiply f (trialEinsteinTaperedPosition hθ (taper_abs hθ₁) p)
  let q := (rotorSpatialInverse V).symm w
  let l := weakHilbert (trialStrongPoint hy')
  let v : TrialColumnSpace := fun i => trialLocalScalarWindow hg hG b
    (trialLocalInputTaper hθ hθ₁ (p.ofLp i))
  have hq : ∀ᵐ k ∂volume, ∀ i, v i k = (q k).ofLp i := by
    apply ae_all_iff.mpr
    intro i
    have he : waveCoord i q = v i :=
      trialEinsteinLocalFourier_component hg hG hθ hθ₁ b hf p i
    exact he ▸ waveCoord_ae i q
  have hl : ∀ᵐ k ∂volume, ∀ i,
      l.ofLp i k = (θ' k : ℂ) * trialScreenProject k (q k).ofLp i := by
    have hCoords (i : Component) : ⇑(p.ofLp i) =ᵐ[volume] fun k => y k i := weakHilbert_coordinates hy i
    have hlCoords (i : Component) : ⇑(l.ofLp i) =ᵐ[volume]
        fun k => trialLocalizedWave g θ θ' b y k i := weakHilbert_coordinates hy' i
    have hActual := trialLocalHilbert_ae hg hG hθ hθ₁ hθ' hθ'₁ b hgi
      (fun i : Component => p.ofLp i) (localInput_integrable hθ hθ₁ hθR p)
    filter_upwards [ae_all_iff.mpr hlCoords, hActual, trialLocalScreenL2_ae hθ' hθ'₁ v, hq]
      with k hlk hActualk hScreen hk i
    rw [hlk i, ← localizedWave_congr_ae g θ θ' b hCoords, ← hActualk i]
    change trialLocalScreenL2 hθ' hθ'₁ v i k = _
    rw [hScreen i, funext hk]
  change l = hilbertFreeSpace.starProjection ((trialEinsteinTaperedPosition hθ' (taper_abs hθ'₁)).adjoint w)
  symm
  apply hilbertFreeSpace.eq_starProjection_of_mem_of_inner_eq_zero (weakHilbert_mem (trialStrongPoint hy'))
  intro z hz
  rw [inner_sub_left, sub_eq_zero, taperedPosition_adjoint,
    ← phaseRealMul_adjoint hθ' (taper_abs hθ'₁), ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]
  change ⟪q, pack (phaseRealMul hθ' (taper_abs hθ'₁) z)⟫_ℝ = ⟪l,z⟫_ℝ
  rw [← phaseVectorIso.inner_map_map l z]
  change ⟪q, pack (phaseRealMul hθ' (taper_abs hθ'₁) z)⟫_ℝ = ⟪pack l, pack z⟫_ℝ
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  have hzScreen : ∀ᵐ k ∂volume, Screen k (fun i => z.ofLp i k) := freeSpace_screen hz
  have hNonzero : ∀ᵐ k : Space3 ∂volume, k ≠ 0 := by
    apply ae_iff.mpr
    rw [show {k : Space3 | ¬ k ≠ 0} = {0} by ext k; simp]
    exact measure_singleton 0
  filter_upwards [phaseVectorL2_ae (phaseRealMul hθ' (taper_abs hθ'₁) z), phaseVectorL2_ae l,
    phaseVectorL2_ae z, ae_all_iff.mpr (phaseRealMul_ae hθ' (taper_abs hθ'₁) z),
    hl, hzScreen, hNonzero] with k hT hL hZ hθk hlk hzk hk
  have ht : pack (phaseRealMul hθ' (taper_abs hθ'₁) z) k = θ' k • pack z k := by
    ext i
    change (pack (phaseRealMul hθ' (taper_abs hθ'₁) z) k).ofLp i = θ' k • (pack z k).ofLp i
    rw [show pack (phaseRealMul hθ' (taper_abs hθ'₁) z) k = _ from hT, show pack z k = _ from hZ]
    exact hθk i
  have hs : pack l k = θ' k • WithLp.toLp 2 (trialScreenProject k (q k).ofLp) := by
    ext i
    change (pack l k).ofLp i = θ' k • trialScreenProject k (q k).ofLp i
    rw [show pack l k = _ from hL]
    exact hlk i
  have hScreen : Screen k (pack z k).ofLp := by
    rw [show pack z k = _ from hZ]
    exact hzk
  change ⟪q k, pack (phaseRealMul hθ' (taper_abs hθ'₁) z) k⟫_ℝ = ⟪pack l k, pack z k⟫_ℝ
  rw [ht, hs, real_inner_smul_right, real_inner_smul_left, fibreScreen_inner k hk (q k) (pack z k) hScreen]

private theorem localizedWave_normalize (g θ θ' : Space3 → ℝ) (b : Space3) (y : Amp)
    {B : ℝ} (hB : 0 < B) :
    trialLocalizedWave (fun s => B⁻¹ * g s) θ θ' b (B • y) = trialLocalizedWave g θ θ' b y := by
  funext p a
  unfold trialLocalizedWave
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun k => by
    have hKernel : trialWindowKernel (fun s => B⁻¹ * g s) b p k =
        (B⁻¹ : ℂ) * trialWindowKernel g b p k := by
      unfold trialWindowKernel
      simp only [Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc, integral_const_mul]
      ring
    change trialWindowKernel (fun s => B⁻¹ * g s) b p k * ((θ k : ℂ) * (B • y) k d) = _
    rw [hKernel]
    simp only [Pi.smul_apply, Complex.real_smul]
    have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
    field_simp

private theorem multiplier_normalize {f : Space3 → ℝ} {B : ℝ} (hB : 0 < B)
    (hf : trialEinsteinMultiplierBound f B) :
    trialEinsteinMultiplierBound (fun z => B⁻¹ * f z) 1 := by
  have hd (z : Space3) : fderiv ℝ (fun s => B⁻¹ * f s) z = B⁻¹ • fderiv ℝ f z :=
    fderiv_const_mul (hf.1 z) _
  have hd₂ (z : Space3) : fderiv ℝ (fderiv ℝ (fun s => B⁻¹ * f s)) z =
      B⁻¹ • fderiv ℝ (fderiv ℝ f) z := by
    rw [funext hd]
    exact fderiv_fun_const_smul (hf.2.1 z) B⁻¹
  refine ⟨hf.1.const_mul _, by rw [funext hd]; exact (hf.2.1.const_smul (B⁻¹ : ℝ)), ?_⟩
  intro z
  have hB' := inv_nonneg.mpr hB.le
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg hB']
    exact (mul_le_mul_of_nonneg_left (hf.2.2 z).1 hB').trans_eq (inv_mul_cancel₀ hB.ne')
  · rw [hd, norm_smul, Real.norm_of_nonneg hB']
    exact (mul_le_mul_of_nonneg_left (hf.2.2 z).2.1 hB').trans_eq (inv_mul_cancel₀ hB.ne')
  · rw [hd₂, norm_smul, Real.norm_of_nonneg hB']
    exact (mul_le_mul_of_nonneg_left (hf.2.2 z).2.2 hB').trans_eq (inv_mul_cancel₀ hB.ne')

/-- The original window convolution has the strong Fourier bound even
for a signed differentiated window whose norm cap differs from one. -/
theorem trialEinsteinDifferentiatedWindow_strongBound {g θ θ' : Space3 → ℝ} {R : ℝ}
    (hg : Measurable g) (hgi : Integrable g)
    (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1)
    (b : Space3) {B : ℝ} (hB : 0 < B) (hf : trialEinsteinMultiplierBound (fun z => g (z-b)) B)
    {y : Amp} (hy : X 2 y) (hy' : X 2 (trialLocalizedWave g θ θ' b y)) :
    ‖phaseEquiv.symm (trialStrongPoint hy').val‖ ≤ 13 * B * ‖phaseEquiv.symm (trialStrongPoint hy).val‖ := by
  let g₀ (z : Space3) := B⁻¹ * g z
  have hF := multiplier_normalize hB hf
  have hG (z : Space3) : |g₀ z| ≤ 1 := by
    have h₀ := (hF.2.2 (z+b)).1
    simpa only [add_sub_cancel_right] using h₀
  have hZ : X 2 (B • y) := x_smul B hy
  have he : trialLocalizedWave g₀ θ θ' b (B • y) = trialLocalizedWave g θ θ' b y := localizedWave_normalize _ _ _ _ _ hB
  have hz' : X 2 (trialLocalizedWave g₀ θ θ' b (B • y)) := he ▸ hy'
  have hEq := localizedWave_factor (measurable_const.mul hg) hG (hgi.const_mul B⁻¹)
    hθ hθ₁ hθR hθ' hθ'₁ b hF hZ hz'
  obtain ⟨w, hw, hNorm⟩ := trialEinsteinScreenedPositionMultiply hF hθ (taper_abs hθ₁) hθ' (taper_abs hθ'₁)
    (trialStrongPoint hZ)
  have hw' : w = trialStrongPoint hz' := weakHilbert_injective (hw.trans hEq.symm)
  have hh : trialStrongPoint hz' = trialStrongPoint hy' := Subtype.ext (congrArg (coordinates 2) he)
  rw [hw', hh, show (trialStrongPoint hZ).val = _ from coordinates_smul B hy,
    map_smul, norm_smul, Real.norm_of_nonneg hB.le] at hNorm
  exact hNorm.trans_eq (by change _ = 13 * B * ‖phaseEquiv.symm (coordinates 2 y)‖; ring)

end QG.Scalar.Scattering
