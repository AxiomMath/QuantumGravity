import QG.Scalar.Dynamics.Einstein.MarkedWords.FrameWait
import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeOrder
import QG.Scalar.Dynamics.Einstein.MarkedWords.PrincipalProbe

/-! The physical probe at the same placement as a signed wait.
Only the one-letter order estimate on the principal is used to
remove the two ordinary factors after the placement. -/

noncomputable section

open Set
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants}

theorem priceFrame_probe {x : Realized c} (f : Factors x) (w : Field x) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    {g : Amp} (hg : Amplitude g) :
    ((priceFrame f).trans (w.W g)).trans (priceFrame f).symm =
      shiftPlaced f (A.W S B g) := by
  apply LinearIsometryEquiv.ext
  intro v
  change f.placement (x.J.symm (w.W g (x.J (f.placement.symm v)))) = _
  rw [field_action x A S B hx w hg,x.J.symm_apply_apply]
  rfl

theorem placed_probe_order (A : Shear c) (B : WhiteBasis) (z : Label)
    (V Z U : Unitary completedHilbert completedHilbert)
    (hI : let J := (V.trans Z).trans U
      OrdinaryBeforeBinding c completedSectors (fun L t =>
        (J.symm.trans (A.W completedSectors B (dilate L ((L*t) • amplitude c.hbar z)))).trans J))
    {p : ℝ} (hp : 0 < p)
    (hZ : PowerOrderOn (base c).F.energy Z univ p p ∧
      PowerOrderOn (base c).F.energy Z.symm univ p p)
    (hU : PowerOrderOn (base c).F.energy U univ p p ∧
      PowerOrderOn (base c).F.energy U.symm univ p p) :
    UniformOrder (base c).F.energy (fun L =>
      (V.symm.trans (A.W completedSectors B (responseProbe L (amplitude c.hbar z)))).trans V) p := by
  have fwd := (UniformOrder.const hZ.1).trans (UniformOrder.const hU.1)
  have rev := (UniformOrder.const hU.2).trans (UniformOrder.const hZ.2)
  obtain ⟨C,hC,step⟩ := (fwd.trans (hI.probe hp)).trans rev
  refine ⟨C,hC,fun L hL v y hy => ?_⟩
  have hg : dilate L ((L*(L⁻¹*L⁻¹)) • amplitude c.hbar z) =
      responseProbe L (amplitude c.hbar z) := by
    have hL₀ := zero_lt_one.trans_le hL
    rw [← mul_assoc, mul_inv_cancel₀ hL₀.ne', one_mul]
    funext k i
    simp only [responseProbe,dilate,Pi.smul_apply,Complex.real_smul]
    ring
  simpa only [hg,LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply] using step L hL v y hy

end QG.Scalar.Dynamics.Radiation
