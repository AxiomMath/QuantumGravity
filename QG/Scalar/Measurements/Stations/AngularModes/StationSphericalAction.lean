import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalInverse
import QG.Scalar.Fields.Operators.LabelDual

/-! The physical rotation action on single-mode outputs of the spherical inverse. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff Classical

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory Boson
open Barriers (modes)
open private faceSigma_test_energy from QG.Scalar.Measurements.NullFaces.Flux.FaceSigmaSeparation
open private rotate_pair rotate_amplitude from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow
open private rotate_inverse from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalEnergy
open private pair_sum_right from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalPhysicalReflection

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {b τ C : ℝ} {χ : Test} {θ : Param}

/-- The proper-rotation Ward identity on all testing labels recovers the
physical rotation of each inverse column almost everywhere. -/
theorem stationSpherical_action
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationEquatorFamily D → StationSphericalWard D →
    ∀ V : Inverse modes D true C, StationWaveReading V (stationProbeFace D) →
    ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ Ioo 0 D.B →
    let Y := fun m : ModeIndex => V.f (fun k => if k = m then g else 0)
    ∀ (m : ModeIndex), m.type = .odd →
      ∀ R : QG.Scalar.Binding.VacancyRotation, QG.Scalar.Laboratory.facePastRotateAmp R.val.symm (Y m) =ᵐ[volume]
        ∑ l, QG.Scalar.Microscopic.partnerAngularRotation modes m.degree R.val m.component l •
          Y {m with component := l} := by
  intro D E hWard V hRead g hg hs Y m hm R
  let A := QG.Scalar.Microscopic.partnerAngularRotation modes m.degree R.val m.component
  let v (l : Fin (2*m.degree+1)) := A l • Y {m with component := l}
  have hY (j : ModeIndex) : Amplitude (Y j) := (V.norm _ (faceSigma_test_energy
    (positive := true) D.regular.2.2.2.2.2.2.1 j hg hs).1).1
  have hv (l : Fin (2*m.degree+1)) : Amplitude (v l) := by
    dsimp only [v]
    rw [← Complex.coe_smul]
    exact amplitude_smul _ (hY _)
  change QG.Scalar.Laboratory.facePastRotateAmp R.val.symm (Y m) =ᵐ[volume] ∑ l, v l
  apply Fields.label_separates (c := c) (rotate_amplitude R.val.symm (hY m))
    (pair_sum_right Finset.univ zero_amplitude v hv).1
  intro w
  obtain ⟨w', hw', hMix⟩ := hWard R.val w
  have hReg := stationSpherical_regular P hχ hz E w
  have hCurl := stationSpherical_curl D modes m (faceWardVariation D w).1
    (faceWardVariation D w').1 (fun a ha u => (hReg a ha u).1)
    (fun a ha u l => (hReg a ha u).2 modes {m with component := l} hm) R hMix
  have hPair := stationSpherical_response P hχ hz E V hRead w w' m
    (fun l => {m with component := l}) A hm (fun _ => hm) hCurl g hg hs
  rw [hw'] at hPair
  have hInverse : facePastRotateAmp R.val (facePastRotateAmp R.val.symm (Y m)) = Y m := by
    simpa only [LinearIsometryEquiv.symm_symm] using rotate_inverse R.val.symm (Y m)
  have hRotate := rotate_pair R.val (amplitude c.hbar w) (facePastRotateAmp R.val.symm (Y m))
  rw [hInverse] at hRotate
  rw [← hRotate, (pair_sum_right Finset.univ (amplitude_valid c.quantum w) v hv).2, Complex.im_sum]
  simpa only [v, ← Complex.coe_smul, pair_smul_right, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using hPair

end QG.Scalar.Measurements.Stations
