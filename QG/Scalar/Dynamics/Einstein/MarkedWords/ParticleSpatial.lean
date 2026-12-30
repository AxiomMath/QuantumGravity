import QG.Scalar.Dynamics.Einstein.MarkedWords.ParticleJoint
import QG.Scalar.Fields.Newton.Cubic.NewtonSpatialTransport

/-! Spatial charges in the fitted and the calibrated frame. The
conjugate of the physical calibration in spectral coordinates is the
radial conjugate of the particle factor. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Recognition QG.Spectral Radiation
open private spatial_graph_of_characters from QG.Scalar.Fields.Newton.Cubic.NewtonSpatialTransport

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x}

theorem particle_momentum (hf : Assigned x f) (j : Fin 3) {u v : x.H.E}
    (h : Graph (x.C.momentum j) u v) :
    Graph (x.C.momentum j) (f.particle u) (f.particle v) := by
  let q (k : Space3) := (k j : ℂ)
  have hq : Measurable q := by unfold q; fun_prop
  let U := (f.radial.symm.trans f.particle).trans f.radial
  have he (v : x.H.E) : x.energyMap (f.particle v) = U (x.energyMap v) := by
    simp only [U, hf.1, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  have hSpace (a : Space3) (z : x.H.E) :
      U (x.F.charge.bounded (character c.hbar (0,a)) z) =
        x.F.charge.bounded (character c.hbar (0,a)) (U z) := by
    have hr := (f.symmetries f.radial (by simp)).2.2.2.1 a
    have hp := (f.symmetries f.particle (by simp)).2.2.2.1 a
    have hi : f.radial.symm (x.F.charge.bounded (character c.hbar (0,a)) z) =
        x.F.charge.bounded (character c.hbar (0,a)) (f.radial.symm z) := by
      apply f.radial.injective
      rw [LinearIsometryEquiv.apply_symm_apply, hr, LinearIsometryEquiv.apply_symm_apply]
    simp only [U, LinearIsometryEquiv.trans_apply, hi, hp, hr]
  have hT := transportGraph x.Q.charges (hq.comp (measurable_snd (α := ℝ)))
  apply (hT _ _).mpr
  rw [he, he]
  exact spatial_graph_of_characters U hSpace hq _ _ ((hT _ _).mp h)

theorem fittedFrame_calibration (hf : Assigned x f) (S : Sectors x.H)
    (l : ℝ) (p r : Amp) (v : x.H.E) :
    fittedFrame f S l 1 r (calibrationChange f S l p r v) =
      f.particle (fittedFrame f S l 1 p v) := by
  simp only [calibrationChange, fittedFrame, particle_frame_eq f hf,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]

end QG.Scalar.Dynamics.Einstein
