import QG.Scalar.Measurements.Area.Enclosures.Enclosure
import QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback

/-! The physical Weyl on the ordinary comoving carrier. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Scalar.Fields
open QG.Scalar.Measurements.Area.Physical

namespace QG.Scalar.Measurements.Area.Synthesis

variable {c : Constants} {x : Realized c}

/-- The exact physical Weyl with the original field identification and
dilation pulled back. -/
def pulledWeyl (w : Field x) (L : ℝ) (f : Amp) : Unitary x.H x.H :=
  ((intervalTransport x L).trans (w.W (dilate L f))).trans (intervalTransport x L).symm

theorem pulledWeyl_unitaryOp (w : Field x) (L : ℝ) (f : Amp) :
    unitaryOp (pulledWeyl w L f) =
      pullOp (intervalTransport x L) (unitaryOp (w.W (dilate L f))) := rfl

/-- The right Wick factor of the actual physical generator on the
undilated carrier. Its linear and cubic terms retain their physical signs. -/
theorem pulledWeyl_apply (w : Field x) (A : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = A.boundary S b) {L : ℝ} (hL : 0 < L) {f : Amp}
    (hf : Amplitude f) (v : x.H.E) :
    let P := (A.form (shift (dilate L f))).pullback (dilationFrame hL)
    pulledWeyl w L f v = S.displacement f (P.action S b (-1 / c.hbar) v) := by
  intro P
  have hF := fock_eq A S b hBoundary
  change (x.F.scaling L).symm (x.J.symm
    (w.W (dilate L f) (x.J (x.F.scaling L v)))) = _
  rw [field_action x A S b hBoundary w (dilate_valid hL hf), x.J.symm_apply_apply, hF]
  change (S.scaling L).symm (A.W S b (dilate L f) (S.scaling L v)) = _
  rw [A.W_apply, Shear.twist, ← WickForm.action_pullback_dilation S b hL]
  apply (S.scaling L).injective
  rw [(S.scaling L).apply_symm_apply, S.scaling_displacement hL hf, (S.scaling L).apply_symm_apply]

end QG.Scalar.Measurements.Area.Synthesis
