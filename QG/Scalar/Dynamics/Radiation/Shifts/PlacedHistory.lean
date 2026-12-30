import QG.Scalar.Dynamics.Radiation.Counting.ClosingListExit
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphWord
import QG.Scalar.Fields.Operators.Extension
import QG.Scalar.Fields.Returns.Closing.RareReturnWord

/-! The full physical history in particle coordinates. The formula applies
at every initial vector and needs no closure of any prefix. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields
open private closingList_exit_cons physicalKickAmplitude physicalKickAmplitude_valid
  from QG.Scalar.Dynamics.Radiation.Counting.ClosingListExit
open private energyMap_wait from QG.Scalar.Fields.Returns.Closing.RareReturnWord

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {f : Factors x}

def placedExit (w : Field x) (f : Factors x) (d : History) (l b : ℝ) : Unitary x.H x.H :=
  (f.particle.trans (exitRun w d l b)).trans f.particle.symm

private theorem placedExit_kick (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (ha : Assigned x f)
    {g : Amp} (hg : Amplitude g) (v : x.H.E) :
    w.W g (f.particle v) = f.particle (pulsePlaced f (A.W S B g) v) := by
  let P := (pulsePrefix f).trans f.regular
  have hJ (u : x.H.E) : x.J u = f.particle (P u) := by rw [ha.2.1]; rfl
  have h := field_action x A S B hx w hg (P.symm v)
  rw [hJ,LinearIsometryEquiv.apply_symm_apply,hJ] at h
  exact h

private theorem placedExit_wait (ha : Assigned x f) (t : ℝ) (v : x.H.E) :
    x.wait t (f.particle v) = f.particle (pulseRadialWait f t v) := by
  apply x.energyMap.injective
  rw [energyMap_wait,ha.1,pulseRadialWait_apply]
  simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem placedExit_cons (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (ha : Assigned x f)
    (z : Label) (T : ℝ) (d : History) {l : ℝ} (hl : 0 < l) (b : ℝ) (v : x.H.E) :
    placedExit w f ((z,T)::d) l b v =
      placedExit w f d l b (pulseRadialWait f (l*T)
        (pulsePlaced f (A.W S B (dilate l ((l*b) • amplitude c.hbar z))) v)) := by
  have hAmp : physicalKickAmplitude c l b z = dilate l ((l*b) • amplitude c.hbar z) := by
    funext k i
    simp only [physicalKickAmplitude,amplitude_smul_label,dilate,Pi.smul_apply,Complex.real_smul]
    push_cast
    ring
  simp only [placedExit,LinearIsometryEquiv.trans_apply]
  rw [closingList_exit_cons,placedExit_kick w A S B hx ha (physicalKickAmplitude_valid hl b z),
    placedExit_wait ha,hAmp]

theorem placedExit_nil (w : Field x) (f : Factors x) (l b : ℝ) (v : x.H.E) :
    placedExit w f [] l b v = v := f.particle.symm_apply_apply v

end QG.Scalar.Dynamics.Radiation
