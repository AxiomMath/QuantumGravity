import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedPlacement
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSuffixData

/-! The exact unplaced particle column after removing the fitted frame. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}

/-- Removing the fitted frame cancels the installed particle and radial factors,
leaving the regular map between the two scalings and displacements. -/
theorem unplaced_particle_frame (w : Field x) {F : Factors x} (h : Assigned x F)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) {z : Amp} (hz : Amplitude (toAmp c z)) :
    let g := toAmp c z
    let p := responseLargeKickCenterLabel A hL g
    let Q := responseLargeKickQuadratic A hL g
    Amplitude p ∧ ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ (y : Amp) (v : x.H.E),
      (fittedFrame F S L 1 y).symm (unplacedFrame w F L z v) =
        ω • (S.displacement (L • toAmp c y)).symm
          ((S.scaling L).symm (F.regular (S.scaling L
            (S.displacement (L • p) (Q.action S B (-1/c.hbar) v))))) := by
  intro g p Q
  obtain ⟨hp, ω, hω, hCut⟩ := cutFrame_displacement w hx hF hL hz
  refine ⟨hp, ω, hω, fun y v => ?_⟩
  simp only [fittedFrame, fittedDisplacement_eq_soft S one_ne_zero, h.1, unplacedFrame,
    LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [hCut v]
  simp only [map_smul, p, Q, g]

end QG.Scalar.Dynamics.Einstein
