import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalInverse
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalMode
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalPair
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalDiagonal
import QG.Scalar.Geometry.Normalization.DifferenceCalculus
import QG.Scalar.BlackHoles.Barriers.Apertures.AperturePortNormDomain

/-! Orthogonal covariance preserves the angular line of a single odd mode. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open Barriers (modes aperture_mode_valid)
open Canonical.StationPlacement (direction)
open Geometry.DifferenceProof (mapValid mapRealSum amplitudeReal)
open QG.Scalar.Evaporation.TerminalPhysicalReflection (angularParity)
open private rotationInv from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit
open private rotate_pair from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow
open private rotate_inverse from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalEnergy
open private pair_sum_right from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalPhysicalReflection

private theorem pair_rotate (U : Space3 ≃ₗᵢ[ℝ] Space3) (f g : Amp) :
    pairAmp (QG.Scalar.Laboratory.facePastRotateAmp U f) g = pairAmp f (QG.Scalar.Laboratory.facePastRotateAmp U.symm g) := by
  have hInv : QG.Scalar.Laboratory.facePastRotateAmp U (QG.Scalar.Laboratory.facePastRotateAmp U.symm g) = g := by
    simpa only [LinearIsometryEquiv.symm_symm] using rotate_inverse U.symm g
  rw [← rotate_pair U f (QG.Scalar.Laboratory.facePastRotateAmp U.symm g), hInv]

theorem stationSpherical_map_mode {T : Amp → Amp} (hT : BoundedReal T)
    (h : ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) {f : Amp}, Amplitude f →
      T (QG.Scalar.Laboratory.facePastRotateAmp U f) =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (T f))
    (j : ModeIndex) (hj : j.type = .odd) {v : ℝ → ℂ} (hv : MemLp v 2 volume) :
    ∃ r : ℝ → ℂ, T (BH.mode modes j v) =ᵐ[volume] fun p i =>
      r ‖p‖ * (BH.angularFiber modes j (direction p) i : ℂ) := by
  let M (m : ModeIndex) := BH.mode modes m v
  let Y (m : ModeIndex) := T (M m)
  have hM (m : ModeIndex) : Amplitude (M m) := aperture_mode_valid modes m hv
  have hY (m : ModeIndex) : Amplitude (Y m) := mapValid hT (hM m)
  have hRotate (m : ModeIndex) (R : QG.Scalar.Binding.VacancyRotation) :
      QG.Scalar.Laboratory.facePastRotateAmp R.val.symm (Y m) =ᵐ[volume]
        ∑ l, QG.Scalar.Microscopic.partnerAngularRotation modes m.degree R.val m.component l • Y {m with component := l} := by
    have hMode : QG.Scalar.Laboratory.facePastRotateAmp R.val.symm (M m) =
        ∑ l, QG.Scalar.Microscopic.partnerAngularRotation modes m.degree R.val m.component l • M {m with component := l} := by
      simpa only [rotationInv, LinearIsometryEquiv.symm_symm, M] using
        stationSpherical_mode modes (rotationInv R) m v
    have hCov := (h R.val.symm (hM m)).symm
    rw [hMode] at hCov
    exact hCov.trans (mapRealSum hT Finset.univ _ (fun _ _ => hM _))
  let U := LinearIsometryEquiv.neg ℝ (E := Space3)
  have hU : U.symm = U := by simp [U]
  have hReflect (m : ModeIndex) :
      QG.Scalar.Laboratory.facePastRotateAmp U (Y m) =ᵐ[volume] angularParity m • Y m := by
    have hMode : QG.Scalar.Laboratory.facePastRotateAmp U (M m) = angularParity m • M m :=
      stationSpherical_reflect modes m v
    have hCov := (h U (hM m)).symm
    rw [hMode] at hCov
    have hMap := mapRealSum hT (Finset.univ : Finset Unit) (fun _ => angularParity m)
      (u := fun _ => M m) (fun _ _ => hM m)
    exact hCov.trans (by simpa only [Fintype.sum_unique, Y] using hMap)
  apply stationSpherical_single (hY j) j
  intro i hne
  apply stationSpherical_tests (hY j) i
  intro w hw hc _
  let F (i m : ModeIndex) := (pairAmp (BH.mode modes i w) (Y m)).im
  have hPairing (k m : ModeIndex) (_ : m.type = .odd) (R : QG.Scalar.Binding.VacancyRotation) :
      (∑ l, QG.Scalar.Microscopic.partnerAngularRotation modes k.degree R.val.symm k.component l *
        F {k with component := l} m) =
      ∑ l, QG.Scalar.Microscopic.partnerAngularRotation modes m.degree R.val m.component l *
        F k {m with component := l} := by
    let a := QG.Scalar.Microscopic.partnerAngularRotation modes m.degree R.val m.component
    let g (l : Fin (2*m.degree+1)) := a l • Y {m with component := l}
    have hg (l : Fin (2*m.degree+1)) : Amplitude (g l) := amplitudeReal (a l) (hY _)
    have hTest := aperture_mode_valid modes k (hw.continuous.memLp_of_hasCompactSupport hc)
    change (∑ l, QG.Scalar.Microscopic.partnerAngularRotation modes k.degree R.val.symm k.component l *
      (pairAmp (BH.mode modes {k with component := l} w) (Y m)).im) =
      ∑ l, a l * F k {m with component := l}
    rw [← stationSpherical_pair_mode R k hw hc (hY m), pair_rotate,
      realFrame_pair_congr EventuallyEq.rfl (hRotate m R),
      (pair_sum_right Finset.univ hTest g hg).2]
    simp only [Complex.im_sum, g, F, ← Complex.coe_smul, pair_smul_right, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hParity (k m : ModeIndex) (hm : m.type = .odd) :
      angularParity k * F k m = -((-1 : ℝ)^m.degree) * F k m := by
    change angularParity k * (pairAmp (BH.mode modes k w) (Y m)).im = _
    rw [← stationSpherical_pair_neg k w (Y m)]
    change (pairAmp (QG.Scalar.Laboratory.facePastRotateAmp U (BH.mode modes k w)) (Y m)).im = _
    rw [pair_rotate, hU, realFrame_pair_congr EventuallyEq.rfl (hReflect m)]
    simp only [← Complex.coe_smul, pair_smul_right, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, angularParity, hm, ite_true, F]
  exact stationSpherical_diagonal modes F hPairing hParity i j hj hne

end QG.Scalar.Measurements.Stations
