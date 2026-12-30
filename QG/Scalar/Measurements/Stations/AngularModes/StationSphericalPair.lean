import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalMode
import QG.Scalar.BlackHoles.Barriers.Apertures.AperturePortNormDomain
import QG.Boson.Products

/-! Rotation and reflection of spherical mode pairings. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null
open QG.Scalar.Barriers (modes)
open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Stations

open QG.Boson
open private pair_sum_right from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalPhysicalReflection

set_option autoImplicit false

theorem stationSpherical_pair_mode (R : QG.Scalar.Binding.VacancyRotation)
    (i : ModeIndex) {v : ℝ → ℂ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    {f : Amp} (hf : Amplitude f) :
    (pairAmp (QG.Scalar.Laboratory.facePastRotateAmp R.val (BH.mode modes i v)) f).im =
      ∑ l, QG.Scalar.Microscopic.partnerAngularRotation modes i.degree R.val.symm i.component l *
        (pairAmp (BH.mode modes {i with component := l} v) f).im := by
  rw [stationSpherical_mode]
  let a (l : Fin (2 * i.degree + 1)) := QG.Scalar.Microscopic.partnerAngularRotation modes i.degree R.val.symm i.component l
  let u (l : Fin (2 * i.degree + 1)) := BH.mode modes {i with component := l} v
  have hu (l : Fin (2 * i.degree + 1)) : Amplitude (a l • u l) := by
    rw [← Complex.coe_smul]
    exact amplitude_smul _
      (Barriers.aperture_mode_valid modes _ (hv.continuous.memLp_of_hasCompactSupport hc))
  change (pairAmp (∑ l, a l • u l) f).im = ∑ l, a l * (pairAmp (u l) f).im
  rw [← pair_conj, (pair_sum_right Finset.univ hf (fun l => a l • u l) hu).2, map_sum]
  simp only [pair_conj, Complex.im_sum, ← Complex.coe_smul, pair_smul_left, Complex.conj_ofReal,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

theorem stationSpherical_pair_neg (i : ModeIndex) (v : ℝ → ℂ) (f : Amp) :
    (pairAmp (QG.Scalar.Laboratory.facePastRotateAmp (LinearIsometryEquiv.neg ℝ (E := Space3))
      (BH.mode modes i v)) f).im =
        QG.Scalar.Evaporation.TerminalPhysicalReflection.angularParity i * (pairAmp (BH.mode modes i v) f).im := by
  rw [stationSpherical_reflect]
  simp only [← Complex.coe_smul, pair_smul_left, Complex.conj_ofReal, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

end QG.Scalar.Measurements.Stations
