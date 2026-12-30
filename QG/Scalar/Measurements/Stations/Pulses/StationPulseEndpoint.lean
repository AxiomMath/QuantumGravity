import QG.Scalar.Measurements.Stations.Pulses.StationPulseIntegral
import QG.Scalar.Measurements.Stations.Pulses.StationPulseTriangle
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceTranslation

/-! Cancellation at the end of a pulse and the remaining common scalar phase. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate Interval

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Shares
open private norm_cis_linear_remainder from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceTranslation

set_option autoImplicit false

theorem stationPulseEndpoint {h : ℝ → ℝ} {σ : ℝ} (hp : pulse h σ) :
    stationPulseLinear h σ σ = 0 ∧ (stationPulseQuadratic h σ σ).re = 0 ∧
    stationPulseOrdered h σ σ = 0 := by
  let f (t : ℝ) := cis (2 * ∫ u in -σ..t, h u)
  let g := stationPulseSlope h σ
  let a := stationPulseLinear h σ
  obtain ⟨hd, hLeft, hRight, hLinear, hQuadratic⟩ := stationPulseMoments hp
  change (∫ t in -σ..σ, g t) = 0 at hLinear
  change (∫ t in -σ..σ, (t : ℂ)^2 * (h t : ℂ) * f t).re = 0 at hQuadratic
  refine ⟨?_, ?_, ?_⟩
  · change 2 * (∫ t in -σ..σ, g t) = 0
    rw [hLinear, mul_zero]
  · have hEq : stationPulseQuadratic h σ σ =
        2 * (∫ t in -σ..σ, (t : ℂ)^2 * (h t : ℂ) * f t) := by
      unfold stationPulseQuadratic
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      simp only [stationPulseSlope, f]
      ring
    rw [hEq, Complex.mul_re, hQuadratic]
    norm_num
  · have hc : Continuous h := (hp.2.1 0).continuous
    have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
    have hg : Continuous g :=
      (Complex.continuous_ofReal.mul (Complex.continuous_ofReal.comp hc)).mul hf
    have ha : Continuous a :=
      continuous_iff_continuousAt.mpr fun t => ((stationPulseIntegral h σ hp).1 t).1.continuousAt
    have hUnit (t : ℝ) : f t * conj (f t) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [f, cis, Complex.norm_exp_I_mul_ofReal, one_pow, Complex.ofReal_one]
    have hTriangle : 4 * (∫ t in -σ..σ, ∫ u in -σ..t, g t * conj (g u)) =
        2 * Complex.I * (∫ t in -σ..σ, (t : ℂ)^2 * (h t : ℂ)) :=
      stationPulseTriangle h hc f hd hUnit hLeft hRight hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2
    have hIntegrand (t : ℝ) : 2 * g t * conj (a t) =
        4 * (∫ u in -σ..t, g t * conj (g u)) := by
      change 2 * g t * conj (2 * ∫ u in -σ..t, g u) = _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.intervalIntegral_conj]
      simp only [map_mul, map_ofNat]
      ring
    have hOrdered : (∫ t in -σ..σ, 2 * g t * conj (a t)) =
        2 * Complex.I * (∫ t in -σ..σ, (t : ℂ)^2 * (h t : ℂ)) := by
      simp_rw [hIntegrand, intervalIntegral.integral_const_mul]
      simpa only [intervalIntegral.integral_const_mul] using hTriangle
    have hFirst : (∫ t in -σ..σ, 2 * Complex.I * (t : ℂ)^2 * (h t : ℂ)) =
        2 * Complex.I * (∫ t in -σ..σ, (t : ℂ)^2 * (h t : ℂ)) := by
      simpa only [mul_assoc] using intervalIntegral.integral_const_mul (2 * Complex.I)
        (fun t : ℝ => (t : ℂ)^2 * (h t : ℂ)) (a := -σ) (b := σ) (μ := volume)
    have hFirstCont : Continuous (fun t : ℝ => 2 * Complex.I * (t : ℂ)^2 * (h t : ℂ)) :=
      (continuous_const.mul (Complex.continuous_ofReal.pow 2)).mul
        (Complex.continuous_ofReal.comp hc)
    have hOrderedCont : Continuous (fun t => 2 * g t * conj (a t)) :=
      (continuous_const.mul hg).mul (Complex.continuous_conj.comp ha)
    change (∫ t in -σ..σ, 2 * Complex.I * (t : ℂ)^2 * (h t : ℂ) - 2 * g t * conj (a t)) = 0
    rw [intervalIntegral.integral_sub (hFirstCont.intervalIntegrable (-σ) σ)
      (hOrderedCont.intervalIntegrable (-σ) σ), hFirst, hOrdered, sub_self]

theorem stationPulsePhase {H : Hilbert} {h : ℝ → ℝ} {σ : ℝ} (hp : pulse h σ)
    (v y : H.E) (m : ℝ) :
    let b := stationPulseQuadratic h σ σ
    ‖v + b • y - cis (b.im * m) • v‖ ≤
      30 * σ^2 * ‖y - (m:ℂ) • v‖ + 2 * (30 * σ^2 * |m|)^2 * ‖v‖ := by
  let b := stationPulseQuadratic h σ σ
  let θ := b.im * m
  have hσ : σ ∈ Icc (-σ) σ := ⟨by linarith [hp.1], le_rfl⟩
  have hb : ‖b‖ ≤ 30 * σ^2 := ((stationPulseIntegral h σ hp).2 σ hσ).2.1
  have hbRe : b.re = 0 := (stationPulseEndpoint hp).2.1
  have hScalar : b * (m : ℂ) = Complex.I * (θ : ℂ) := by
    have hImag : b = Complex.I * (b.im : ℂ) := by
      simpa only [hbRe, Complex.ofReal_zero, zero_add, mul_comm] using (Complex.re_add_im b).symm
    calc
      _ = (Complex.I * (b.im : ℂ)) * (m : ℂ) := congrArg (· * (m : ℂ)) hImag
      _ = _ := by simp only [θ, Complex.ofReal_mul, mul_assoc]
  have hθ : |θ| ≤ 30 * σ^2 * |m| := by
    change |b.im * m| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm b).trans hb) (abs_nonneg m)
  have hRem : ‖cis θ - 1 - Complex.I * (θ : ℂ)‖ ≤ 2 * (30 * σ^2 * |m|)^2 :=
    (norm_cis_linear_remainder θ).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hθ 2) (by norm_num))
  have hSplit : v + b • y - cis θ • v =
      b • (y - (m : ℂ) • v) - (cis θ - 1 - Complex.I * (θ : ℂ)) • v := by
    rw [smul_sub b, smul_smul, hScalar, sub_smul, sub_smul, one_smul]
    abel
  change ‖v + b • y - cis θ • v‖ ≤ _
  rw [hSplit]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul]
  exact add_le_add (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hRem (norm_nonneg _))

end QG.Scalar.Measurements.Stations
