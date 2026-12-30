import QG.Scalar.Fields.Reconstruction.SourceFlight
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSuffixData
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall

/-! The true and free signed clocks in the fitted particle frame. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics
open private lowerClock_freeUnitary lowerClock_freeUnitary_symm
  from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds
open private energyMap_wait from QG.Scalar.Fields.Returns.Closing.RareReturnWord
open private physicalWait_symm from QG.Scalar.Fields.Reconstruction.SourceFlight

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

def responseFree (x : Realized c) (T : ℝ) : Unitary x.H x.H :=
  lowerClock_freeUnitary x T

def responseFreeWait (f : Factors x) (t : ℝ) : Unitary x.H x.H :=
  (f.particle.symm.trans (responseFree x t)).trans f.particle

def responseParticleStep (f : Factors x) (S : Sectors x.H) (L T : ℝ) (y : Amp) :
    Unitary x.H x.H :=
  ((Radiation.fittedFrame f S L 1 y).trans (x.wait (L*T))).trans
    (Radiation.fittedFrame f S L 1 (freeFlight T y)).symm

private theorem scaled_toAmp_freeFlight (c : Constants) (L T : ℝ) (y : Amp) :
    L • toAmp c (freeFlight T y) = freeFlight T (L • toAmp c y) := by
  funext k i
  simp only [toAmp, weightedAmp, Pi.smul_apply, freeFlight, Complex.real_smul]
  ring

/-- The physical wait in the fitted frame is the moving radial clock. -/
theorem responseParticleStep_eq_softMovingClock (f : Factors x) (S : Sectors x.H)
    (L T : ℝ) (y : Amp) (v : x.H.E) :
    responseParticleStep f S L T y v = Radiation.softMovingClock f S L T (L • toAmp c y) v := by
  simp only [responseParticleStep, Radiation.fittedFrame,
    Radiation.fittedDisplacement_eq_soft S one_ne_zero, Radiation.softMovingClock,
    LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.trans_apply, energyMap_wait, LinearIsometryEquiv.apply_symm_apply,
    scaled_toAmp_freeFlight]

/-- In the assigned fitted frame the ideal particle wait is the scaled free clock. -/
theorem responseFreeWait_fitted (f : Factors x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (hAssigned : Assigned x f)
    {L : ℝ} (hL : 0 < L) (T : ℝ) {y : Amp} (hy : Amplitude (toAmp c y)) :
    ((Radiation.fittedFrame f S L 1 y).trans (responseFreeWait f (L*T))).trans
      (Radiation.fittedFrame f S L 1 (freeFlight T y)).symm = responseFree x T := by
  ext v
  simp only [Radiation.fittedFrame, Radiation.fittedDisplacement_eq_soft S one_ne_zero,
    hAssigned.1, responseFreeWait, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply, scaled_toAmp_freeFlight]
  let g : Amp := L • toAmp c y
  have hg : Amplitude g := amplitude_smul (L : ℂ) hy
  change (S.displacement (freeFlight T g)).symm
    ((S.scaling L).symm (x.F.free (L*T) (S.scaling L (S.displacement g v)))) = x.F.free T v
  rw [hF, S.free_scaling c.quantum hL, S.free_displacement c.quantum T hg,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]

/-- Reversal starts the physical wait at the flown label. -/
theorem responseParticleStep_symm (f : Factors x) (S : Sectors x.H) (L T : ℝ) (y : Amp) :
    (responseParticleStep f S L T y).symm = responseParticleStep f S L (-T) (freeFlight T y) := by
  ext v
  simp only [responseParticleStep, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.trans_apply, physicalWait_symm, mul_neg, ← freeFlight_add_time,
    add_neg_cancel, freeFlight_zero]

/-- The inverse of the free clock uses the opposite date. -/
theorem responseFree_symm (x : Realized c) (T : ℝ) : (responseFree x T).symm = responseFree x (-T) := by
  ext v
  exact lowerClock_freeUnitary_symm T v

end QG.Scalar.Fields
