import QG.Scalar.Measurements.Area.Focusing.FlatConePairing
import QG.Scalar.Measurements.Area.Traces.RadialPlancherel
import QG.Scalar.Measurements.Area.Traces.RadialGram
import QG.Scalar.Measurements.Area.Exterior.Fourier
import QG.Scalar.Measurements.Area.Multipoles.DipoleEnergy

/-! Positive-frequency identities for compact profiles on the real line. -/

noncomputable section

open Filter MeasureTheory Set FourierTransform QG.ScalarModel.Null
open scoped ContDiff FourierTransform Topology

namespace QG.Scalar.Measurements.Stations

open Area.Cone
open private LineData LineData.mk LineData.smooth LineData.derivMem LineData.derivInt
  LineData.decayPos LineData.decayNeg complexProfile fourier_deriv_improper line_half_pairing
  from QG.Scalar.Measurements.Area.Focusing.FlatConePairing
open private lineFourier_scaled from QG.Scalar.Measurements.Area.Exterior.Fourier
open private transform1_half_plancherel from QG.Scalar.Measurements.Area.Multipoles.DipoleEnergy

set_option autoImplicit false

private theorem stationRay_compactLineData {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) : LineData f := by
  have hD : Continuous (deriv f) := hf.continuous_deriv (by simp)
  exact LineData.mk (hf.of_le (by simp)) (hf.continuous.memLp_of_hasCompactSupport hs)
    (hD.memLp_of_hasCompactSupport hs.deriv) (hD.integrable_of_hasCompactSupport hs.deriv)
    (hs.is_zero_at_infty.mono_left atTop_le_cocompact)
    (hs.is_zero_at_infty.mono_left atBot_le_cocompact)

/-- For a real compact profile, the positive-frequency derivative energy is
half the full line energy, and the imaginary Gram pairing gives the derivative pairing. -/
theorem stationRayFourier {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    let W : ℝ → ℝ := fun ξ => ξ^2 * ‖transform1 f ξ‖^2
    IntegrableOn W (Ioi 0) ∧ (∫ ξ in Ioi (0:ℝ), W ξ) = (∫ x, (deriv f x)^2)/2 ∧
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        2 * (radialGram f g).im = ∫ x, deriv f x * g x := by
  intro W
  have hF := stationRay_compactLineData hf hs
  have hD := LineData.derivInt hF
  have hD₂ := LineData.derivMem hF
  have hq : 0 < 2*Real.pi := by positivity
  have hS : (Real.sqrt (2*Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hq).ne'
  have hEq : EqOn W (fun ξ => ‖transform1 (deriv f) ξ‖^2) (Ioi 0) := by
    intro ξ hξ
    have h := fourier_deriv_improper (LineData.smooth hF) hD
      (LineData.decayPos hF) (LineData.decayNeg hF) (mem_Ioi.mp hξ).ne'
    change (𝓕 (complexProfile (deriv f))) (ξ / (2*Real.pi)) = _ at h
    rw [lineFourier_scaled hD, ← mul_div_assoc, mul_div_cancel_left₀ _ hq.ne'] at h
    have hDeriv : transform1 (deriv f) ξ = (ξ : ℂ) * Complex.I * transform1 f ξ :=
      mul_left_cancel₀ hS (h.trans (by ring))
    simp only [W, hDeriv, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      mul_pow, Real.norm_eq_abs, sq_abs]
  refine ⟨(Area.Exterior.transform1_normSq hD hD₂).1.integrableOn.congr_fun
    hEq.symm measurableSet_Ioi, ?_, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ioi hEq]
    exact transform1_half_plancherel hD hD₂
  · intro g hg hgs
    simpa only [radialGram, mul_assoc] using
      (line_half_pairing hF (stationRay_compactLineData hg hgs)).1

end QG.Scalar.Measurements.Stations
