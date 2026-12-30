import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRadialTest
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationClip
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDilation

/-! The two taper readings are stationary along dilated restricted radial phases. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private orbit_radial_test_apply from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRadialTest

set_option autoImplicit false

theorem orbit_taper_form_radial_zero (j : ℕ) (i : Fin 2) {B : ℝ} (hB : 0 < B)
    {A : Set Space3} {x : Amp} (hx : Amplitude x) (hv : Amplitude (orbitRadialTest A x)) :
    orbitTaperForm j i (orbitDilate hB (orbitPoint hx)) (orbitDilate hB (orbitPoint hv)) = 0 := by
  let T := orbitCalibrationTaper j i
  let f := weightAmp T (dilate B x)
  let g := weightAmp T (dilate B (orbitRadialTest A x))
  have hRep {y : Amp} (hy : Amplitude y) :
      weightAmp T (frameRep (orbitDilate hB (orbitPoint hy))) =ᵐ[volume] weightAmp T (dilate B y) := by
    filter_upwards [orbit_dilate_point_rep hB hy] with p hp
    rw [weightAmp, weightAmp, hp]
  have hPoint (p : Space3) (a : Component) :
      g p a = (Complex.I * ((A.indicator (fun k => ‖k‖) (B • p) : ℝ) : ℂ)) * f p a := by
    simp only [f, g, weightAmp, Pi.smul_apply, smul_eq_mul, dilate, orbit_radial_test_apply]
    ring
  have hSkew : pairAmp g f = -pairAmp f g := by
    rw [pairAmp, pairAmp, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun p => by
      dsimp only
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hPoint]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring)
  have hReal := congrArg Complex.re ((pair_conj f g).trans hSkew)
  simp only [Complex.conj_re, Complex.neg_re] at hReal
  rw [orbitTaperForm_apply, realFrame_pair_congr (hRep hx) (hRep hv)]
  change (pairAmp f g).re = 0
  linarith

theorem orbit_clip_radial_fderiv_zero (j : ℕ) {B : ℝ} (hB : 0 < B) {A : Set Space3} {x : Amp}
    (hx : Amplitude x) (hv : Amplitude (orbitRadialTest A x)) :
    fderiv ℝ (orbitClip j) (Real.sqrt B • orbitDilate hB (orbitPoint hx))
      (Real.sqrt B • orbitDilate hB (orbitPoint hv)) = 0 := by
  have hZero (i : Fin 2) :
      orbitTaperForm j i (Real.sqrt B • orbitDilate hB (orbitPoint hx))
        (Real.sqrt B • orbitDilate hB (orbitPoint hv)) = 0 := by
    simp only [map_smul, smul_apply, smul_eq_mul,
      orbit_taper_form_radial_zero j i hB hx hv, mul_zero]
  rw [orbit_clip_fderiv]
  simp only [hZero, mul_zero, add_zero]

end QG.Scalar.Dynamics.Einstein
