import QG.Scalar.Fields.Reconstruction.WaveFourierCut
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Spatial derivative commutation needed to differentiate the cut equation
when multiplication by a coefficient produces frequencies outside the ball. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace LineDeriv SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel

private abbrev F := Lp.fourierTransformₗᵢ Space3 ℂ

theorem waveL2_distribution_derivative (u v : WaveFourierL2) (j : Axis)
    (f : Space3 → ℂ) (hf : Differentiable ℝ f)
    (hu : ⇑u =ᵐ[volume] f)
    (hv : ⇑v =ᵐ[volume] fun x => fderiv ℝ f x (axis j)) :
    (v : 𝓢'(Space3, ℂ)) = ∂_{axis j} (u : 𝓢'(Space3, ℂ)) := by
  ext φ
  rw [TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply]
  simp only [neg_apply, neg_smul, integral_neg]
  have hφ := φ.memLp 2 volume
  have hdφ := (∂_{axis j} φ).memLp 2 volume
  have h₁ : MemLp f 2 volume := (memLp_congr_ae hu).mp (Lp.memLp u)
  have h₂ : MemLp (fun x => fderiv ℝ f x (axis j)) 2 volume :=
    (memLp_congr_ae hv).mp (Lp.memLp v)
  have h' : MemLp (fun x => fderiv ℝ (⇑φ) x (axis j)) 2 volume := by
    convert hdφ using 1
    exact funext fun x => (SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _).symm
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure Space3)) (f := f) (g := ⇑φ) (v := axis j)
    (h₂.integrable_mul hφ) (h₁.integrable_mul h') (h₁.integrable_mul hφ)
    (fun x _ => hf x) (fun x _ => φ.differentiableAt)
  calc
    _ = ∫ x, fderiv ℝ f x (axis j) * φ x := by
      apply integral_congr_ae
      filter_upwards [hv] with x hx
      rw [hx, smul_eq_mul, mul_comm]
    _ = -(∫ x, f x * fderiv ℝ (⇑φ) x (axis j)) := by linear_combination hIBP
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      rw [hx, SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul, mul_comm]

/-- Identify an actual distributional derivative by its exact Fourier
symbol, without requiring separate pointwise differentiability. -/
theorem wave_fourier_of_distribution_derivative (u v : WaveFourierL2) (j : Axis)
    (hder : (v : 𝓢'(Space3, ℂ)) = ∂_{axis j} (u : 𝓢'(Space3, ℂ))) :
    ⇑(F v) =ᵐ[volume] fun k => ((2 * Real.pi * k j : ℝ) * Complex.I) * F u k := by
  let w (k : Space3) : ℂ := ⟪k, axis j⟫_ℝ
  have hw (k : Space3) : w k = k j := by
    simpa [w, axis] using (EuclideanSpace.inner_single_right j (1 : ℝ) k)
  let b (k : Space3) : ℂ := ((2 * Real.pi * k j : ℝ) * Complex.I)
  have hb (k : Space3) : b k = (2 * (Real.pi : ℂ) * Complex.I) * w k := by
    rw [hw]
    simp [b]
    ring
  have hcont : Continuous b := by
    dsimp [b]
    fun_prop
  have hm (v : WaveFourierL2) : LocallyIntegrable (⇑(F v)) volume :=
    (Lp.memLp (F v)).locallyIntegrable (by norm_num)
  apply ae_eq_of_integral_contDiff_smul_eq (hm v) ((hm u).continuous_mul hcont)
  intro φ hφ hc
  let φc := Complex.ofRealCLM ∘ φ
  let ψ := (hc.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ)
  have hd := congrArg (fun z : 𝓢'(Space3, ℂ) => 𝓕 z)
    hder
  rw [Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_lineDerivOp_eq,
    Lp.fourier_toTemperedDistribution_eq] at hd
  have ht := congrArg (fun z : 𝓢'(Space3, ℂ) => z ψ) hd
  have hwt : w.HasTemperateGrowth := by
    dsimp [w]
    fun_prop
  simp only [smul_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply] at ht
  change (∫ k, ψ k • (F v) k) =
    (2 * (Real.pi : ℂ) * Complex.I) • ∫ k, (SchwartzMap.smulLeftCLM ℂ w ψ) k • (F u) k at ht
  rw [← integral_smul] at ht
  change (∫ k, ψ k • F v k) = ∫ k, ψ k * (b k * F u k)
  rw [ht]
  apply integral_congr_ae
  filter_upwards with k
  rw [SchwartzMap.smulLeftCLM_apply hwt, hb]
  simp only [smul_eq_mul]
  ring

private theorem waveL2_fourier_derivative (u v : WaveFourierL2) (j : Axis)
    (f : Space3 → ℂ) (hf : Differentiable ℝ f)
    (hu : ⇑u =ᵐ[volume] f)
    (hv : ⇑v =ᵐ[volume] fun x => fderiv ℝ f x (axis j)) :
    ⇑(F v) =ᵐ[volume] fun k => ((2 * Real.pi * k j : ℝ) * Complex.I) * F u k :=
  wave_fourier_of_distribution_derivative u v j
    (waveL2_distribution_derivative u v j f hf hu hv)

/-- Smooth functions with an L² coordinate derivative commute with the
sharp ball projection, even when their own spectrum is not bounded. -/
theorem spatialWaveCutoff_derivative (n : ℕ) (j : Axis) (u v : WaveFourierL2)
    (f : Space3 → ℂ) (hf : Differentiable ℝ f)
    (hu : ⇑u =ᵐ[volume] f)
    (hv : ⇑v =ᵐ[volume] fun x => fderiv ℝ f x (axis j)) :
    spatialWaveCutoff n v = spatialWaveCutDerivative n j u := by
  apply F.injective
  apply Lp.ext
  filter_upwards [spatialWaveCutoff_fourier_ae n v,
    spatialWaveCutDerivative_fourier_ae n j u,
    waveL2_fourier_derivative u v j f hf hu hv] with k h₁ h₂ h₃
  change F (spatialWaveCutoff n v) k = _ at h₁
  change F (spatialWaveCutDerivative n j u) k = _ at h₂
  rw [h₁,h₂]
  classical
  by_cases hk : k ∈ Metric.ball (0 : Space3) (n : ℝ) <;>
    simp [waveCutSpectrum, hk, h₃, F]

end QG.Scalar.Fields
