import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Integrating the absolutely convergent time-test Fourier series against a fixed mode. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWaveTestSeries {l : ℝ} (hl : 0 < l)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 l))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hEnd : φ 0 = φ l)
    (hSum : Summable (fun j : ℤ => ‖fourierCoeffOn hl (fun t => (φ t : ℂ)) j‖))
    (k : ℤ) :
    HasSum (fun j : ℤ => fourierCoeffOn hl (fun t => (φ t : ℂ)) j *
      ∫ t in (0:ℝ)..l, f t * (fourier (k+j) (t : AddCircle l) : ℂ))
      (∫ t in (0:ℝ)..l, f t * (φ t : ℂ) * (fourier k (t : AddCircle l) : ℂ)) := by
  let : Fact (0 < l) := ⟨hl⟩
  let ψ : ℝ → ℂ := fun t => (φ t : ℂ)
  let Φ : C(AddCircle l, ℂ) := ⟨AddCircle.liftIoc l 0 ψ,
    AddCircle.liftIoc_zero_continuous (congrArg (fun x : ℝ => (x : ℂ)) hEnd)
      (Complex.continuous_ofReal.comp hφ).continuousOn⟩
  have hCoeff (j : ℤ) : fourierCoeff Φ j = fourierCoeffOn hl ψ j := by
    change fourierCoeff (AddCircle.liftIoc l 0 ψ) j = _
    rw [fourierCoeff_liftIoc_eq]
    congr 1
    exact zero_add l
  have hSeries : Summable (fourierCoeff Φ) := hSum.of_norm.congr fun j => (hCoeff j).symm
  let P (j : ℤ) (t : ℝ) := fourierCoeffOn hl ψ j * (f t * fourier (k+j) (t : AddCircle l))
  have hInt (j : ℤ) : IntegrableOn (P j) (Ioc (0:ℝ) l) := by
    have hMode : Continuous (fun t : ℝ => fourier (k+j) (t : AddCircle l)) :=
      (map_continuous (fourier (k+j))).comp (AddCircle.continuous_mk' l)
    have hP : ContinuousOn (P j) (Icc 0 l) :=
      continuousOn_const.mul (hf.mul hMode.continuousOn)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hl.le).mp
      (hP.intervalIntegrable_of_Icc hl.le)
  have hAbs : Summable (fun j => ∫ t in Ioc (0:ℝ) l, ‖P j t‖) := by
    simpa only [P, norm_mul, fourier_apply, Circle.norm_coe, mul_one, integral_const_mul]
      using hSum.mul_right (∫ t in Ioc (0:ℝ) l, ‖f t‖)
  have hPoint (t : ℝ) (ht : t ∈ Ioc 0 l) :
      HasSum (fun j => P j t) (f t * ψ t * fourier k (t : AddCircle l)) := by
    have hVal : Φ (t : AddCircle l) = ψ t := by
      change AddCircle.liftIoc l 0 ψ (t : AddCircle l) = ψ t
      exact AddCircle.liftIoc_zero_coe_apply ht
    have h := (has_pointwise_sum_fourier_series_of_summable hSeries (t : AddCircle l)).mul_right
      (f t * fourier k (t : AddCircle l))
    simp only [hCoeff, hVal, smul_eq_mul] at h
    convert h using 1
    · funext j
      dsimp only [P]
      rw [fourier_add]
      ring
    · ring
  have hAE : (fun t => ∑' j, P j t) =ᵐ[volume.restrict (Ioc 0 l)]
      (fun t => f t * ψ t * fourier k (t : AddCircle l)) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht => (hPoint t ht).tsum_eq
  have hTransfer := hasSum_integral_of_summable_integral_norm hInt hAbs
  rw [integral_congr_ae hAE] at hTransfer
  simpa only [P, ψ, intervalIntegral.integral_of_le hl.le, integral_const_mul] using hTransfer

end QG.Scalar.Measurements.Stations
