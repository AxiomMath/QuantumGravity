import QG.Scalar.Dynamics.Einstein.MarkedWords.CutExpansion
import QG.Scalar.Dynamics.Einstein.MarkedWords.UnplacedParticle
import QG.Scalar.Dynamics.Einstein.Fluctuations.UnplacedWait
import QG.Scalar.Dynamics.Einstein.MarkedWords.SegmentApprox

/-! `sp:II:dy:moving` and `sp:II:face-tests`. Start in the displaced cut, change to the
fitted particle coordinates, fly for the signed duration, then undo the change at the
actual fitted exit. -/

noncomputable section
open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open QG.Scalar.Geometry (tangentComp tangentInv)

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {f : Factors x} {w : Field x}
    {L t : ℕ → ℝ} {y z p q : ℕ → Amp} {R T U : ℕ → Tangent}

def particleChange (w : Field x) (f : Factors x) (S : Sectors x.H) (L : ℝ) (y p : Amp) :
    Unitary x.H x.H :=
  (unplacedFrame w f L y).trans (fittedFrame f S L 1 p).symm

def particleFlight (f : Factors x) (S : Sectors x.H) (L t : ℝ) (p q : Amp) :
    Unitary x.H x.H :=
  ((fittedFrame f S L 1 p).trans (x.wait (L*t))).trans (fittedFrame f S L 1 q).symm

/-- The physical particle basis at either end uses the same radial
and particle factors. Both cancel in the change of coordinates. -/
theorem particleChange_apply (w : Field x) (h : Assigned x f) (S : Sectors x.H)
    (l : ℝ) (y p : Amp) (v : x.H.E) :
    particleChange w f S l y p v = (S.displacement (l • toAmp c p)).symm
      ((S.scaling l).symm (f.regular (x.J.symm (cutFrame w l y v)))) := by
  simp only [particleChange, fittedFrame, fittedDisplacement_eq_soft S one_ne_zero, h.1,
    unplacedFrame, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]

theorem particle_changes_wait (hL : Tendsto L atTop atTop)
    (hStart : CutExpansion S c.hbar L (fun n => particleChange w f S (L n) (y n) (p n)) R)
    (hTime : CutExpansion S c.hbar L (fun n => particleFlight f S (L n) (t n) (p n) (q n)) T)
    (hEnd : CutExpansion S c.hbar L (fun n => particleChange w f S (L n) (z n) (q n)) U) :
    ∃ V, UnplacedExpansion w f S L t y z V ∧ ∀ n,
      ImplementsCut S (V n) (tangentComp (tangentComp (R n) (T n)) (tangentInv (U n))) := by
  obtain ⟨V,hV,forward,backward,expansion⟩ :=
    (hStart.trans hTime hL).trans (hEnd.symm hL) hL
  refine ⟨V,⟨forward,backward,?_⟩,hV⟩
  intro v hv a ha
  obtain ⟨u,hu,hError⟩ := expansion v hv (a+1) (by positivity)
  refine ⟨u,hu,?_⟩
  filter_upwards [hL.eventually_gt_atTop 1,hError] with n hn he
  apply SegmentDefect.of_lt
  simp only [particleChange, particleFlight, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply] at he
  apply lt_of_le_of_lt _ (Real.rpow_lt_rpow_of_exponent_lt hn
    (show -(a+1) < -a by linarith))
  rwa [← (unplacedFrame w f (L n) (z n)).symm.norm_map, map_sub,
    LinearIsometryEquiv.symm_apply_apply]

/-- When the fitted particle moves freely, only the difference from
the true clock has to be expanded. -/
theorem particle_flight_free (hF : x.F = S.fock c.hbar)
    (h : ForwardExpansion (S.jointEnergy c.hbar 1) L
      (fun n => responseParticleStep f S (L n) (t n) (p n))
      (fun n => responseFree x (t n))) :
    CutExpansion S c.hbar L
      (fun n => particleFlight f S (L n) (t n) (p n) (freeFlight (t n) (p n)))
      (fun n => freeCutTangent (t n)) := by
  refine ⟨fun n => responseFree x (t n),fun n => freeCut_implements S hF (t n),
    fun _ hv => hv.responseFree hF t,?_,h⟩
  intro v hv
  simp only [responseFree_symm]
  exact hv.responseFree hF (fun n => -t n)

end QG.Scalar.Dynamics.Einstein
