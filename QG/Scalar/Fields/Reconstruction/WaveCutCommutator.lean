import QG.Scalar.Fields.Reconstruction.WaveWeakDerivative
import QG.Scalar.Fields.Reconstruction.WaveGalerkin

/-! Differentiating the projected spatial generator produces the standard
symmetric principal generator and commutators with differentiated coefficients. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Fields

open ScalarModel

/-- The derivative through a bounded multiplier on the cut range. -/
theorem waveCut_product_derivative (n : ℕ) (j : Axis)
    (a a' : WaveCoefficient) (A : Space3 → ℂ) (hA : Differentiable ℝ A)
    (ha : ⇑a =ᵐ[volume] A)
    (ha' : ⇑a' =ᵐ[volume] fun x => fderiv ℝ A x (axis j))
    (u : WaveFourierL2) (hu : spatialWaveCutoff n u = u) :
    spatialWaveCutDerivative n j (waveCoefficientMul a u) =
      spatialWaveCutoff n (waveCoefficientMul a (spatialWaveCutDerivative n j u) +
        waveCoefficientMul a' u) := by
  symm
  let U := waveCutRepresentative n u
  have hU := (waveCutRepresentative_smooth n u).differentiable (by simp)
  have hrep := waveCutRepresentative_ae n u
  rw [hu] at hrep
  refine spatialWaveCutoff_derivative n j _ _ (fun x => A x * U x) (hA.mul hU) ?_ ?_
  · filter_upwards [waveCoefficientMul_ae a u, ha, hrep] with x h₁ h₂ h₃
    rw [h₁,h₂,← h₃]
  · filter_upwards [Lp.coeFn_add (waveCoefficientMul a (spatialWaveCutDerivative n j u))
      (waveCoefficientMul a' u), waveCoefficientMul_ae a (spatialWaveCutDerivative n j u),
      waveCoefficientMul_ae a' u, ha, ha', hrep, waveCut_L2_derivative_ae n j u] with
      x h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [h₁]
    change waveCoefficientMul a (spatialWaveCutDerivative n j u) x +
      waveCoefficientMul a' u x = _
    rw [h₂,h₃,h₄,h₅,h₇,← h₆, fderiv_fun_mul (hA x) (hU x)]
    simp [mul_comm]

private abbrev F := Lp.fourierTransformₗᵢ Space3 ℂ

/-- One may differentiate a projected state without inserting a second
projection. -/
theorem spatialWaveCutDerivative_cutoff (n : ℕ) (j : Axis) (v : WaveFourierL2) :
    spatialWaveCutDerivative n j (spatialWaveCutoff n v) = spatialWaveCutDerivative n j v := by
  apply F.injective
  apply Lp.ext
  filter_upwards [spatialWaveCutDerivative_fourier_ae n j (spatialWaveCutoff n v),
    spatialWaveCutDerivative_fourier_ae n j v, spatialWaveCutoff_fourier_ae n v] with x h₁ h₂ h₃
  change F (spatialWaveCutDerivative n j (spatialWaveCutoff n v)) x = _ at h₁
  change F (spatialWaveCutDerivative n j v) x = _ at h₂
  change F (spatialWaveCutoff n v) x = _ at h₃
  rw [h₁,h₂]
  unfold waveCutSpectrum
  classical
  by_cases hx : x ∈ Metric.ball (0 : Space3) (n : ℝ)
  · simp only [indicator_of_mem hx]
    change _ * F (spatialWaveCutoff n v) x = _ * F v x
    rw [h₃, indicator_of_mem hx]
  · simp [hx]

/-- All coordinate derivatives with the same ball projection commute. -/
theorem spatialWaveCutDerivative_comm (n : ℕ) (i j : Axis) (v : WaveFourierL2) :
    spatialWaveCutDerivative n i (spatialWaveCutDerivative n j v) =
      spatialWaveCutDerivative n j (spatialWaveCutDerivative n i v) := by
  apply F.injective
  apply Lp.ext
  filter_upwards [spatialWaveCutDerivative_fourier_ae n i (spatialWaveCutDerivative n j v),
    spatialWaveCutDerivative_fourier_ae n j (spatialWaveCutDerivative n i v),
    spatialWaveCutDerivative_fourier_ae n i v, spatialWaveCutDerivative_fourier_ae n j v] with
    x h₁ h₂ h₃ h₄
  change F (spatialWaveCutDerivative n i (spatialWaveCutDerivative n j v)) x = _ at h₁
  change F (spatialWaveCutDerivative n j (spatialWaveCutDerivative n i v)) x = _ at h₂
  change F (spatialWaveCutDerivative n i v) x = _ at h₃
  change F (spatialWaveCutDerivative n j v) x = _ at h₄
  rw [h₁,h₂]
  unfold waveCutSpectrum
  classical
  by_cases hx : x ∈ Metric.ball (0 : Space3) (n : ℝ)
  · simp only [indicator_of_mem hx]
    change _ * F (spatialWaveCutDerivative n j v) x = _ * F (spatialWaveCutDerivative n i v) x
    rw [h₃,h₄]
    ring
  · simp [hx]

/-- Componentwise derivative on the projected spatial vector. -/
def waveProjectDerivative {ι : Type*} [Fintype ι] (n : ℕ) (j : Axis) :
    (ι → WaveFourierL2) →L[ℂ] (ι → WaveFourierL2) :=
  ContinuousLinearMap.pi fun i => spatialWaveCutDerivative n j ∘L ContinuousLinearMap.proj i

theorem waveProjectDerivative_project {ι : Type*} [Fintype ι] (n : ℕ) (j : Axis)
    (u : ι → WaveFourierL2) :
    waveProjectDerivative n j (waveProject n u) = waveProjectDerivative n j u := by
  funext i
  exact spatialWaveCutDerivative_cutoff n j (u i)

theorem waveProject_projectDerivative {ι : Type*} [Fintype ι] (n : ℕ) (j : Axis)
    (u : ι → WaveFourierL2) :
    waveProject n (waveProjectDerivative n j u) = waveProjectDerivative n j u := by
  funext i
  exact spatialWaveCutoff_cutDerivative n j (u i)

set_option maxHeartbeats 600000 in
/-- Differentiating the compressed spatial generator introduces only
products with the differentiated coefficients. -/
theorem waveCutCore_derivative {ι : Type*} [Fintype ι] (n : ℕ) (j : Axis)
    (A A' : Axis → ι → ι → WaveCoefficient) (B B' : ι → ι → WaveCoefficient)
    (a : Axis → ι → ι → Space3 → ℂ) (b : ι → ι → Space3 → ℂ)
    (hA : ∀ k i l, Differentiable ℝ (a k i l))
    (hB : ∀ i l, Differentiable ℝ (b i l))
    (ha : ∀ k i l, ⇑(A k i l) =ᵐ[volume] a k i l)
    (hb : ∀ i l, ⇑(B i l) =ᵐ[volume] b i l)
    (ha' : ∀ k i l, ⇑(A' k i l) =ᵐ[volume] fun x => fderiv ℝ (a k i l) x (axis j))
    (hb' : ∀ i l, ⇑(B' i l) =ᵐ[volume] fun x => fderiv ℝ (b i l) x (axis j))
    (u : ι → WaveFourierL2) :
    waveProjectDerivative n j (waveCutCore n A B u) =
      waveProject n (waveCutCore n A B (waveProjectDerivative n j u) + waveCutCore n A' B' u) := by
  funext i
  change spatialWaveCutDerivative n j (waveCutCore n A B u i) =
    spatialWaveCutoff n (waveCutCore n A B (waveProjectDerivative n j u) i + waveCutCore n A' B' u i)
  simp only [waveCutCore_apply, map_add, map_sum]
  have hd (k : Axis) (l : ι) :
      spatialWaveCutDerivative n j (waveCoefficientMul (A k i l) (spatialWaveCutDerivative n k (u l))) =
        spatialWaveCutoff n (waveCoefficientMul (A k i l)
          (spatialWaveCutDerivative n k (waveProjectDerivative n j u l))) +
          spatialWaveCutoff n (waveCoefficientMul (A' k i l) (spatialWaveCutDerivative n k (u l))) := by
    rw [waveCut_product_derivative n j _ _ _ (hA k i l) (ha k i l) (ha' k i l) _
      (spatialWaveCutoff_cutDerivative n k (u l)), map_add, spatialWaveCutDerivative_comm n j k]
    rfl
  have hz (l : ι) :
      spatialWaveCutDerivative n j (waveCoefficientMul (B i l) (spatialWaveCutoff n (u l))) =
        spatialWaveCutoff n (waveCoefficientMul (B i l)
          (spatialWaveCutoff n (waveProjectDerivative n j u l))) +
          spatialWaveCutoff n (waveCoefficientMul (B' i l) (spatialWaveCutoff n (u l))) := by
    have hp : spatialWaveCutoff n (waveProjectDerivative n j u l) =
        spatialWaveCutDerivative n j (u l) := spatialWaveCutoff_cutDerivative n j (u l)
    rw [hp, waveCut_product_derivative n j _ _ _ (hB i l) (hb i l) (hb' i l) _
      (spatialWaveCutoff_idem n (u l)), map_add, spatialWaveCutDerivative_cutoff]
  simp only [hd, hz, Finset.sum_add_distrib]
  abel

/-- The time derivative of a spatially differentiated cut solution is
the original compressed generator with the coefficient commutator and
the differentiated forcing. The closed-interval derivative is unchanged. -/
theorem waveCut_evolution_derivative {ι : Type*} [Fintype ι] (n : ℕ) (j : Axis)
    (A A' : Axis → ι → ι → WaveCoefficient) (B B' : ι → ι → WaveCoefficient)
    (a : Axis → ι → ι → Space3 → ℂ) (b : ι → ι → Space3 → ℂ)
    (hA : ∀ k i l, Differentiable ℝ (a k i l))
    (hB : ∀ i l, Differentiable ℝ (b i l))
    (ha : ∀ k i l, ⇑(A k i l) =ᵐ[volume] a k i l)
    (hb : ∀ i l, ⇑(B i l) =ᵐ[volume] b i l)
    (ha' : ∀ k i l, ⇑(A' k i l) =ᵐ[volume] fun x => fderiv ℝ (a k i l) x (axis j))
    (hb' : ∀ i l, ⇑(B' i l) =ᵐ[volume] fun x => fderiv ℝ (b i l) x (axis j))
    (u : ℝ → ι → WaveFourierL2) (s s' : ι → WaveFourierL2) (t : ℝ)
    (hs : waveProjectDerivative n j s = waveProject n s')
    (hder : HasDerivAt u (waveProject n (waveCutCore n A B (u t) + s)) t) :
    HasDerivAt (fun τ => waveProjectDerivative n j (u τ))
      (waveProject n (waveCutCore n A B (waveProjectDerivative n j (u t)) +
        (waveCutCore n A' B' (u t) + s'))) t := by
  have hd := ((waveProjectDerivative n j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hder
  refine hd.congr_deriv ?_
  change waveProjectDerivative n j (waveProject n (waveCutCore n A B (u t) + s)) = _
  rw [waveProjectDerivative_project, map_add, hs, waveCutCore_derivative n j A A' B B' a b hA hB
    ha hb ha' hb', ← map_add, add_assoc]

end QG.Scalar.Fields
