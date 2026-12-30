import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationVelocity
import QG.Scalar.Geometry.Normalization.Vacuum

/-! Restricted radial tests for the real Hamiltonian velocity pairing. -/

noncomputable section

open Set
open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open QG.Scalar.Geometry (weighted_amplitude_of_X)
open private weighted_amp_pair from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

set_option autoImplicit false

/-- The infinitesimal radial phase rotation supported on `A`. -/
def orbitRadialTest (A : Set Space3) (x : Amp) : Amp :=
  Complex.I • weightAmp (fun p => ‖p‖) (A.indicator x)

private theorem orbit_radial_test_apply (A : Set Space3) (x : Amp) (p : Space3) (a : Component) :
    orbitRadialTest A x p a =
      (Complex.I * ((A.indicator (fun k => ‖k‖) p : ℝ) : ℂ)) * x p a := by
  by_cases hp : p ∈ A <;> simp [orbitRadialTest, weightAmp, hp, mul_assoc]

theorem orbit_radial_test_bound {A : Set Space3} {x : Amp} (hA : MeasurableSet A) (hx : X 2 x) :
    Amplitude (orbitRadialTest A x) ∧ normAmp (orbitRadialTest A x) ≤ xNorm 2 x := by
  let w := A.indicator (fun p : Space3 => ‖p‖)
  have hw (p : Space3) : |w p| ≤ 1 * bracket p ^ 2 := by
    rw [one_mul, bracket, Real.sq_sqrt (by positivity)]
    by_cases hp : p ∈ A
    · rw [show w p = ‖p‖ from indicator_of_mem hp _, abs_of_nonneg (norm_nonneg _)]
      nlinarith [sq_nonneg (‖p‖ - 1)]
    · rw [show w p = 0 from indicator_of_notMem hp _, abs_zero]
      positivity
  obtain ⟨hValid, hNorm⟩ := weighted_amplitude_of_X hx (measurable_norm.indicator hA) hw
  have hEq : orbitRadialTest A x = Complex.I • weightedAmp x w := by
    funext p a
    simp only [orbit_radial_test_apply, Pi.smul_apply, weightedAmp, Complex.real_smul, smul_eq_mul,
      mul_assoc, w]
  rw [hEq]
  refine ⟨amplitude_smul _ hValid, ?_⟩
  rw [← ampLp_norm (amplitude_smul Complex.I hValid), ampLp_smul _ hValid, norm_smul,
    Complex.norm_I, one_mul, ampLp_norm hValid]
  simpa only [one_mul] using hNorm

theorem orbit_radial_test_support {A : Set Space3} (x : Amp) {p : Space3} (hp : p ∉ A) :
    orbitRadialTest A x p = 0 := by
  ext a
  simp [orbit_radial_test_apply, hp]

theorem orbit_radial_test_pair (F : screenSpace →L[ℝ] ℝ) {A : Set Space3} {x : Amp}
    (hv : Amplitude (orbitRadialTest A x)) :
    2 * (pairAmp (orbitVelocity F) (A.indicator x)).re = F (orbitPoint hv) := by
  rw [orbit_riesz_apply F hv, orbitVelocity, orbitRadialTest, pair_smul_left, pair_smul_right]
  change 2 * (conj (-Complex.I / 2) *
    pairAmp (weightedAmp (orbitRiesz F) (fun p => ‖p‖)) (A.indicator x)).re =
    (Complex.I * pairAmp (orbitRiesz F) (weightedAmp (A.indicator x) (fun p => ‖p‖))).re
  rw [weighted_amp_pair]
  rw [← Complex.re_ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  have hTwo : conj (2 : ℂ) = 2 := by
    simpa only [Complex.ofReal_ofNat] using Complex.conj_ofReal (2 : ℝ)
  rw [map_div₀, map_neg, Complex.conj_I, hTwo]
  norm_num
  ring

end QG.Scalar.Dynamics.Einstein
