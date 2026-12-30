import QG.Scalar.Geometry.Dirichlet.Plancherel
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! Self-adjoint ball projection and bounded spatial derivative on the
Fourier-projected wave equation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal ENat InnerProductSpace Topology FourierTransform

namespace QG.Scalar.Fields

open ScalarModel

abbrev WaveFourierL2 := Lp ℂ 2 (volume : Measure Space3)

/-- Bounded multiplication in spatial or frequency coordinates. -/
def waveL2Multiplier {w : Space3 → ℂ} {C : ℝ}
    (hw : Measurable w) (hC : ∀ k, ‖w k‖ ≤ C) : WaveFourierL2 →L[ℂ] WaveFourierL2 :=
  let h : MemLp w ∞ volume := memLp_top_of_bound hw.aestronglyMeasurable C (Eventually.of_forall hC)
  ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2) (h.toLp w)

theorem waveL2Multiplier_ae {w : Space3 → ℂ} {C : ℝ}
    (hw : Measurable w) (hC : ∀ k, ‖w k‖ ≤ C) (v : WaveFourierL2) :
    ⇑(waveL2Multiplier hw hC v) =ᵐ[volume] fun k => w k * v k := by
  let h : MemLp w ∞ volume := memLp_top_of_bound hw.aestronglyMeasurable C (Eventually.of_forall hC)
  exact ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (h.toLp w) v).trans
    (h.coeFn_toLp.mono fun k hk => by change h.toLp w k * v k = _; rw [hk])

theorem waveL2Multiplier_norm {w : Space3 → ℂ} {C : ℝ}
    (hw : Measurable w) (hC : ∀ k, ‖w k‖ ≤ C) : ‖waveL2Multiplier hw hC‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hC 0)) fun v => ?_
  apply Lp.norm_le_mul_norm_of_ae_le_mul (g := v)
  filter_upwards [waveL2Multiplier_ae hw hC v] with k hk
  rw [hk,norm_mul]
  exact mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _)

theorem waveL2Multiplier_inner {w : Space3 → ℂ} {C : ℝ}
    (hw : Measurable w) (hC : ∀ k, ‖w k‖ ≤ C) (hu : ∀ k, star (w k) = w k)
    (v u : WaveFourierL2) :
    ⟪waveL2Multiplier hw hC v,u⟫_ℂ = ⟪v,waveL2Multiplier hw hC u⟫_ℂ := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [waveL2Multiplier_ae hw hC v,waveL2Multiplier_ae hw hC u] with k hv hku
  rw [hv,hku]
  have hfix : (starRingEnd ℂ) (w k) = w k := hu k
  simp [RCLike.inner_apply,hfix,mul_assoc,mul_comm (w k)]

private def waveBallSymbol (n : ℕ) : Space3 → ℂ :=
  (Metric.ball (0 : Space3) (n : ℝ)).indicator (fun _ => 1)

private theorem waveBallSymbol_measurable (n : ℕ) : Measurable (waveBallSymbol n) :=
  measurable_const.indicator Metric.isOpen_ball.measurableSet

private theorem waveBallSymbol_bound (n : ℕ) (k : Space3) : ‖waveBallSymbol n k‖ ≤ 1 := by
  classical
  by_cases hk : k ∈ Metric.ball (0 : Space3) (n : ℝ) <;> simp [waveBallSymbol,hk]

private def waveBallFrequency (n : ℕ) : WaveFourierL2 →L[ℂ] WaveFourierL2 :=
  waveL2Multiplier (waveBallSymbol_measurable n) (waveBallSymbol_bound n)

private abbrev waveFourier := Lp.fourierTransformₗᵢ Space3 ℂ

/-- Sharp Fourier ball projection on physical Lebesgue L². -/
def spatialWaveCutoff (n : ℕ) : WaveFourierL2 →L[ℂ] WaveFourierL2 :=
  waveFourier.symm.toLinearIsometry.toContinuousLinearMap ∘L waveBallFrequency n ∘L waveFourier.toLinearIsometry.toContinuousLinearMap

theorem spatialWaveCutoff_fourier_ae (n : ℕ) (v : WaveFourierL2) :
    ⇑(waveFourier (spatialWaveCutoff n v)) =ᵐ[volume]
      (Metric.ball (0 : Space3) (n : ℝ)).indicator (⇑(waveFourier v)) := by
  have h : waveFourier (spatialWaveCutoff n v) = waveBallFrequency n (waveFourier v) := by
    simp [spatialWaveCutoff]
  rw [h]
  refine (waveL2Multiplier_ae (waveBallSymbol_measurable n) (waveBallSymbol_bound n) (waveFourier v)).mono fun k hk => ?_
  unfold waveBallFrequency
  rw [hk]
  classical
  by_cases hn : k ∈ Metric.ball (0 : Space3) (n : ℝ) <;> simp [waveBallSymbol,hn]

theorem spatialWaveCutoff_norm (n : ℕ) : ‖spatialWaveCutoff n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖waveFourier.symm (waveBallFrequency n (waveFourier v))‖ ≤ 1 * ‖v‖
  rw [LinearIsometryEquiv.norm_map]
  exact ((waveBallFrequency n).le_opNorm _).trans (by
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right (waveL2Multiplier_norm _ _) (norm_nonneg _))

theorem spatialWaveCutoff_idem (n : ℕ) (v : WaveFourierL2) :
    spatialWaveCutoff n (spatialWaveCutoff n v) = spatialWaveCutoff n v := by
  apply waveFourier.injective
  apply Lp.ext
  filter_upwards [spatialWaveCutoff_fourier_ae n (spatialWaveCutoff n v),
    spatialWaveCutoff_fourier_ae n v] with k hk hkv
  classical
  by_cases hn : k ∈ Metric.ball (0 : Space3) (n : ℝ) <;> simp [hk,hkv,hn]

/-- Self-adjointness in exactly the physical L² norm used in the energy
calculation. -/
theorem spatialWaveCutoff_inner (n : ℕ) (v u : WaveFourierL2) :
    ⟪spatialWaveCutoff n v,u⟫_ℂ = ⟪v,spatialWaveCutoff n u⟫_ℂ := by
  rw [← waveFourier.inner_map_map, ← waveFourier.inner_map_map (x := v)]
  change ⟪waveFourier (waveFourier.symm (waveBallFrequency n (waveFourier v))),waveFourier u⟫_ℂ =
    ⟪waveFourier v,waveFourier (waveFourier.symm (waveBallFrequency n (waveFourier u)))⟫_ℂ
  simp only [LinearIsometryEquiv.apply_symm_apply]
  apply waveL2Multiplier_inner
  intro k
  classical
  by_cases hn : k ∈ Metric.ball (0 : Space3) (n : ℝ) <;> simp [waveBallSymbol,hn]

private def wavePartialSymbol (n : ℕ) (j : Axis) : Space3 → ℂ :=
  (Metric.ball (0 : Space3) (n : ℝ)).indicator (fun k => (2 * Real.pi * k j : ℝ) * Complex.I)

private theorem wavePartialSymbol_measurable (n : ℕ) (j : Axis) :
    Measurable (wavePartialSymbol n j) :=
  (by fun_prop : Measurable (fun k : Space3 => (2 * Real.pi * k j : ℝ) * Complex.I)).indicator
    Metric.isOpen_ball.measurableSet

private theorem wavePartialSymbol_bound (n : ℕ) (j : Axis) (k : Space3) :
    ‖wavePartialSymbol n j k‖ ≤ 2 * Real.pi * n := by
  classical
  by_cases hk : k ∈ Metric.ball (0 : Space3) (n : ℝ)
  · have h := (PiLp.norm_apply_le k j).trans (mem_ball_zero_iff.mp hk).le
    rw [wavePartialSymbol, indicator_of_mem hk, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · simp only [wavePartialSymbol, indicator_of_notMem hk, norm_zero]
    positivity

/-- A coordinate derivative after projection to the Fourier ball. -/
def spatialWaveCutDerivative (n : ℕ) (j : Axis) : WaveFourierL2 →L[ℂ] WaveFourierL2 :=
  waveFourier.symm.toLinearIsometry.toContinuousLinearMap ∘L
    waveL2Multiplier (wavePartialSymbol_measurable n j) (wavePartialSymbol_bound n j) ∘L
      waveFourier.toLinearIsometry.toContinuousLinearMap

theorem spatialWaveCutDerivative_norm (n : ℕ) (j : Axis) :
    ‖spatialWaveCutDerivative n j‖ ≤ 2 * Real.pi * n := by
  let M := waveL2Multiplier (wavePartialSymbol_measurable n j) (wavePartialSymbol_bound n j)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖waveFourier.symm (M (waveFourier v))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact (M.le_opNorm _).trans (by
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right (waveL2Multiplier_norm _ _) (norm_nonneg _))

/-- The truncated Fourier derivative commutes with the ball projection. -/
theorem spatialWaveCutoff_cutDerivative (n : ℕ) (j : Axis) (v : WaveFourierL2) :
    spatialWaveCutoff n (spatialWaveCutDerivative n j v) = spatialWaveCutDerivative n j v := by
  apply waveFourier.injective
  apply Lp.ext
  have h : waveFourier (spatialWaveCutDerivative n j v) =
      waveL2Multiplier (wavePartialSymbol_measurable n j) (wavePartialSymbol_bound n j)
        (waveFourier v) := by simp [spatialWaveCutDerivative]
  filter_upwards [spatialWaveCutoff_fourier_ae n (spatialWaveCutDerivative n j v),
    show ⇑(waveFourier (spatialWaveCutDerivative n j v)) =ᵐ[volume]
      fun k => wavePartialSymbol n j k * waveFourier v k from
        h.symm ▸ waveL2Multiplier_ae (wavePartialSymbol_measurable n j)
          (wavePartialSymbol_bound n j) (waveFourier v)] with k hp hd
  classical
  by_cases hk : k ∈ Metric.ball (0 : Space3) (n : ℝ)
  · rw [hp, indicator_of_mem hk]
  · rw [hp, indicator_of_notMem hk, hd, wavePartialSymbol, indicator_of_notMem hk, zero_mul]

/-- A concrete frequency representative supported in the open Fourier ball. -/
def waveCutSpectrum (n : ℕ) (v : WaveFourierL2) : Space3 → ℂ :=
  (Metric.ball (0 : Space3) (n : ℝ)).indicator (⇑(waveFourier v))

theorem waveCutSpectrum_integrable (n : ℕ) (v : WaveFourierL2) :
    Integrable (waveCutSpectrum n v) := by
  apply (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2
  exact integrableOn_Lp_of_measure_ne_top (waveFourier v) (by norm_num) measure_ball_lt_top.ne

theorem waveCutSpectrum_moment_integrable (n m : ℕ) (v : WaveFourierL2) :
    Integrable (fun k => ‖k‖ ^ m * ‖waveCutSpectrum n v k‖) := by
  refine ((waveCutSpectrum_integrable n v).norm.const_mul ((n : ℝ) ^ m)).mono'
    ((measurable_norm.pow_const m).aestronglyMeasurable.mul
      (waveCutSpectrum_integrable n v).aestronglyMeasurable.norm) ?_
  filter_upwards with k
  rw [Real.norm_of_nonneg (by positivity)]
  classical
  by_cases hk : k ∈ Metric.ball (0 : Space3) (n : ℝ)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (mem_ball_zero_iff.mp hk).le _) (norm_nonneg _)
  · simp [waveCutSpectrum, hk]

/-- The physical-space representative of the cut state given by the
inverse Fourier integral. -/
def waveCutRepresentative (n : ℕ) (v : WaveFourierL2) : Space3 → ℂ :=
  𝓕⁻ (waveCutSpectrum n v)

theorem waveCutRepresentative_ae (n : ℕ) (v : WaveFourierL2) :
    waveCutRepresentative n v =ᵐ[volume] ⇑(spatialWaveCutoff n v) := by
  have h := spatialWaveCutoff_fourier_ae n v
  have hm : MemLp (waveCutSpectrum n v) 2 volume :=
    (memLp_congr_ae h).mp (Lp.memLp (waveFourier (spatialWaveCutoff n v)))
  have he : hm.toLp (waveCutSpectrum n v) = waveFourier (spatialWaveCutoff n v) := by
    exact Lp.ext (hm.coeFn_toLp.trans h.symm)
  have hi := QG.Geometry.fourierInv_ae_eq_Lp (waveCutSpectrum_integrable n v) hm
  change waveCutRepresentative n v =ᵐ[volume] ⇑(waveFourier.symm (hm.toLp _)) at hi
  rwa [he, LinearIsometryEquiv.symm_apply_apply] at hi

theorem waveCutRepresentative_smooth (n : ℕ) (v : WaveFourierL2) :
    ContDiff ℝ (⊤ : ℕ∞) (waveCutRepresentative n v) := by
  have h : waveCutRepresentative n v = fun x => 𝓕 (waveCutSpectrum n v) (-x) :=
    funext (Real.fourierInv_eq_fourier_neg _)
  rw [h]
  exact (Real.contDiff_fourier (fun m _ => waveCutSpectrum_moment_integrable n m v)).comp contDiff_neg

theorem spatialWaveCutDerivative_fourier_ae (n : ℕ) (j : Axis) (v : WaveFourierL2) :
    ⇑(waveFourier (spatialWaveCutDerivative n j v)) =ᵐ[volume]
      fun k => ((2 * Real.pi * k j : ℝ) * Complex.I) * waveCutSpectrum n v k := by
  have h : waveFourier (spatialWaveCutDerivative n j v) =
      waveL2Multiplier (wavePartialSymbol_measurable n j) (wavePartialSymbol_bound n j)
        (waveFourier v) := by simp [spatialWaveCutDerivative]
  rw [h]
  refine (waveL2Multiplier_ae (wavePartialSymbol_measurable n j) (wavePartialSymbol_bound n j)
    (waveFourier v)).mono fun k hk => ?_
  rw [hk]
  classical
  by_cases hn : k ∈ Metric.ball (0 : Space3) (n : ℝ) <;>
    simp [wavePartialSymbol, waveCutSpectrum, hn]

/-- The Fourier symbol is exactly the physical coordinate derivative of
the smooth representative, including the sign and the (2\pi) factor. -/
theorem waveCutRepresentative_partial (n : ℕ) (j : Axis) (v : WaveFourierL2) (x : Space3) :
    fderiv ℝ (waveCutRepresentative n v) x (axis j) =
      waveCutRepresentative n (spatialWaveCutDerivative n j v) x := by
  let L : Space3 →L[ℝ] Space3 →L[ℝ] ℝ := -(innerSL ℝ (E := Space3))
  let f := waveCutSpectrum n v
  have he (g : Space3 → ℂ) (y : Space3) :
      𝓕⁻ g y = VectorFourier.fourierIntegral Real.fourierChar volume L.toLinearMap₁₂ g y := by
    simp [Real.fourierInv_eq, VectorFourier.fourierIntegral, L]
    rfl
  have hf := waveCutSpectrum_integrable n v
  have hf' : Integrable (fun k => ‖k‖ * ‖f k‖) := by
    simpa only [pow_one] using waveCutSpectrum_moment_integrable n 1 v
  have hfreq : waveCutSpectrum n (spatialWaveCutDerivative n j v) =ᵐ[volume]
      fun k => ((2 * Real.pi * k j : ℝ) * Complex.I) * f k := by
    have hfix := spatialWaveCutoff_cutDerivative n j v
    have hball := spatialWaveCutoff_fourier_ae n (spatialWaveCutDerivative n j v)
    rw [hfix] at hball
    exact hball.symm.trans (spatialWaveCutDerivative_fourier_ae n j v)
  unfold waveCutRepresentative
  rw [show (𝓕⁻ (waveCutSpectrum n v)) = _ from funext (he _), he]
  rw [VectorFourier.fderiv_fourierIntegral L hf hf']
  have hd : Integrable (VectorFourier.fourierSMulRight L f) := by
    refine (hf'.const_mul (2 * Real.pi * ‖L‖)).mono'
      hf.aestronglyMeasurable.fourierSMulRight ?_
    filter_upwards with k
    exact (VectorFourier.norm_fourierSMulRight_le L f k).trans (le_of_eq (by ring))
  rw [Real.fourierIntegral_continuousLinearMap_apply' hd]
  unfold VectorFourier.fourierIntegral
  apply integral_congr_ae
  filter_upwards [hfreq] with k hk
  rw [hk]
  congr 1
  rw [VectorFourier.fourierSMulRight_apply]
  have hi : (innerSL ℝ (E := Space3)) k (axis j) = k j :=
    by simpa [axis] using (EuclideanSpace.inner_single_right j (1 : ℝ) k)
  simp only [L, neg_apply, hi, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem waveCut_L2_derivative_ae (n : ℕ) (i : Axis) (v : WaveFourierL2) :
    ⇑(spatialWaveCutDerivative n i v) =ᵐ[volume] fun x =>
      fderiv ℝ (waveCutRepresentative n v) x (axis i) := by
  have h := waveCutRepresentative_ae n (spatialWaveCutDerivative n i v)
  rw [spatialWaveCutoff_cutDerivative] at h
  simp_rw [waveCutRepresentative_partial]
  exact h.symm

end QG.Scalar.Fields
