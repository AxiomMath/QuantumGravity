import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleBetween
import QG.Scalar.Dynamics.Einstein.Fluctuations.RegularChange
import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedPlacement

/-! Exact factors of the change from the cut to the fitted particle frame. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

/-- The Wick action is followed by placement in the displaced frame and the
regular change of coordinates, up to the common phase of the first kick. -/
theorem response_change_factors {c : Constants} {x : Realized c} (w : Field x)
    {f : Factors x} (h : Assigned x f) {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    {l : ℝ} (hl : 0 < l) {y : Amp} (hy : Amplitude (toAmp c y)) (p : Amp) :
    let g := responseLargeKickCenterLabel A hl (toAmp c y)
    let D := (S.displacement (l • g)).trans (S.scaling l)
    let V := (D.trans (newtonPlacement f)).trans D.symm
    let Q := (responseLargeKickQuadratic A hl (toAmp c y)).action S B (-1/c.hbar)
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ v, responseChange w f S l y p v =
      ω • regularChange f A S hl y p (V (Q v)) := by
  intro g D V Q
  obtain ⟨_, ω, hω, hCut⟩ := cutFrame_displacement w hx hF hl hy
  have hPlaced (v : x.H.E) : cutFrame w l y v =
      ω • f.particle (f.regular (newtonPlacement f (D (Q v)))) := by
    calc
      cutFrame w l y v = x.J (x.J.symm (cutFrame w l y v)) := (x.J.apply_symm_apply _).symm
      _ = _ := by rw [hCut v, map_smul, h.2.1]; rfl
  have hReg (v : x.H.E) : newtonRegularFrame f A S hl (toAmp c y) v = f.regular (D v) := rfl
  have hV (v : x.H.E) : D (V v) = newtonPlacement f (D v) := D.apply_symm_apply _
  refine ⟨ω, hω, fun v => ?_⟩
  simp only [responseChange, regularChange, fittedFrame, h.1,
    LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.trans_apply, hPlaced, map_smul,
    LinearIsometryEquiv.symm_apply_apply, hReg, hV]

end QG.Scalar.Fields
