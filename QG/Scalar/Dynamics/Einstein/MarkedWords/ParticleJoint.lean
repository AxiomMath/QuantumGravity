import QG.Scalar.Dynamics.Einstein.MarkedWords.ParticleChanges
import QG.Scalar.Dynamics.Einstein.MarkedWords.UndoCentre
import QG.Scalar.Dynamics.Einstein.MarkedWords.FramePowers
import QG.Scalar.Integration.Propagation.RegisteredJointSum

/-! The actual unplaced column in the displaced particle coordinates.
Interpolate after cancelling the radial and particle maps. The joint
graph is needed only on the regular factor. -/

noncomputable section
open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open private framePowers_map from QG.Scalar.Dynamics.Einstein.MarkedWords.FramePowers

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {A : Shear c} {B : WhiteBasis}
  {S : Sectors x.H} {f : Factors x} {w : Field x}
  {L : ℕ → ℝ} {p y : ℕ → Amp} {R : ℕ → Tangent}

theorem particle_change_joint (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) (hf : Assigned x f)
    (hReg : QG.Scalar.Integration.JointOrders (S.fock c.hbar) f.regular)
    (hL : Tendsto L atTop atTop) (hy : FittedCentre c L y) (hp : FittedCentre c L p)
    (change : CutExpansion S c.hbar L (fun n => particleChange w f S (L n) (y n) (p n)) R)
    {v : ℕ → x.H.E} (hv : JointColumn (S.jointEnergy c.hbar 1) L v) :
    JointColumn (S.jointEnergy c.hbar 1) L (fun n =>
      (fittedFrame f S (L n) 1 (p n)).symm (unplacedFrame w f (L n) (y n) (v n))) := by
  apply change.joint c.quantum hL hv
  simp only [particleChange_apply w hf]
  exact (framePowers_map (S.joint_nonnegative c.quantum zero_le_one)
    (hReg.sum c.quantum).1 hL (cut_unidentified_powers w hx hF hL hy.moments hv)).undo_centre hL hp

/-- Passing from the fitted particle coordinates to the displaced oscillator reading of
`sp:II:dy:calibrated`. -/
def calibrationChange (f : Factors x) (S : Sectors x.H) (l : ℝ) (p r : Amp) : Unitary x.H x.H :=
  ((fittedDisplacement (x := x) S l 1 p).trans f.particle).trans
    (fittedDisplacement (x := x) S l 1 r).symm

theorem calibrationChange_apply (hf : Assigned x f) (hF : x.F = S.fock c.hbar)
    (l : ℝ) (p r : Amp) (u : x.H.E) :
    calibrationChange f S l p r ((fittedFrame f S l 1 p).symm u) =
      (S.displacement (l • toAmp c r)).symm ((x.F.scaling l).symm u) := by
  simp only [calibrationChange, fittedFrame, fittedDisplacement_eq_soft S one_ne_zero, hF, hf.1,
    LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.apply_symm_apply]
  rfl

end QG.Scalar.Dynamics.Einstein
