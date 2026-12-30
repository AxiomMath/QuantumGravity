import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseUndo
import QG.Scalar.Dynamics.Einstein.Rotations.RotationProduct
import QG.Scalar.Dynamics.Einstein.Rotations.RotationRegular

/-! Regular changes from the forward and inverse laboratory rotations. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open Scattering.RadialRegistration (base)
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {L : ℕ → ℝ}

private theorem rotation_kick_valid (A : Shear c) {l : ℝ} (hl : 0 < l)
    {a : Amp} (ha : Amplitude a) : Amplitude (scaleKickCentre A l a) := by
  rw [scaleKickCentre, dite_eq_left hl, responseLargeKickCenterLabel]
  exact amplitude_add ha (amplitude_smul _ (config_valid _))

/-- Identify the entry of the forward laboratory rotation with the
scaled shear label of the regular change. -/
theorem RotationCut.forward (f : Factors (base c)) (A : Shear c)
    (hl : ∀ n, 0 < L n) {y p : ℕ → Amp}
    (hy : ∀ n, Amplitude (toAmp c (y n))) (hp : ∀ n, Amplitude (p n))
    (h : RotationCut c L
      (broadFrameLabel c L (fun n => scaleKickCentre A (L n) (toAmp c (y n))))
      (broadFrameLabel c L p) (fun _ => f.regular)) :
    ∃ R, RotationLimit R ∧ RegularCut f A completedSectors hl y (fun n => toEnergy c (p n)) R := by
  refine h.regular f A hl (fun n => rotation_kick_valid A (hl n) (hy n))
    (fun n => (amplitude_congr (toAmp_toEnergy c (p n))).mpr (hp n)) ?_
    (fun n => toAmp_toEnergy c (p n))
  intro n
  rw [scaleKickCentre, dite_eq_left (hl n)]

/-- Undo the shear on the outgoing laboratory label of the inverse
rotation to recover the entry centre of the forward regular change. -/
theorem RotationCut.backward (f : Factors (base c)) (A : Shear c)
    (hl : ∀ n, 0 < L n) (hL : Tendsto L atTop atTop) {p x : ℕ → Amp}
    (hp : ∀ n, Amplitude (p n)) (hx : ∀ n, Amplitude (x n))
    (h : RotationCut c L (broadFrameLabel c L p) (broadFrameLabel c L x)
      (fun _ => f.regular.symm)) :
    ∃ R, RotationLimit R ∧ RegularCut f A completedSectors hl
      (fun n => toEnergy c (responseUndo A (L n) (x n))) (fun n => toEnergy c (p n)) R := by
  let u (n : ℕ) := responseUndo A (L n) (x n)
  have hu (n : ℕ) : Amplitude (u n) :=
    amplitude_sub (hx n) (amplitude_sub (rotation_kick_valid A (hl n) (hx n)) (hx n))
  have hEntry (n : ℕ) : x n =ᵐ[volume] responseLargeKickCenterLabel A (hl n)
      (toAmp c (toEnergy c (u n))) := by
    have hCanon := toAmp_toEnergy c (u n)
    have hMatch := (scale_kick_congr A (hl n) ((amplitude_congr hCanon).mpr (hu n)) (hu n) hCanon).1
    rw [scale_kick_undo A (hl n) (hx n), scaleKickCentre, dite_eq_left (hl n)] at hMatch
    exact hMatch.symm
  have hForward : RotationCut c L (broadFrameLabel c L x) (broadFrameLabel c L p)
      (fun _ => f.regular) := by
    have hReverse := h.symm hL
    change RotationCut c L (broadFrameLabel c L x) (broadFrameLabel c L p)
      (fun _ => (f.regular.symm).symm) at hReverse
    simpa only [LinearIsometryEquiv.symm_symm] using hReverse
  exact hForward.regular f A hl hx
    (fun n => (amplitude_congr (toAmp_toEnergy c (p n))).mpr (hp n))
    hEntry (fun n => toAmp_toEnergy c (p n))

end QG.Scalar.Dynamics.Einstein
