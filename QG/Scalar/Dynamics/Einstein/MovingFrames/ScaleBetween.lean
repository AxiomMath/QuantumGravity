import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleBridge
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleClockFrame

/-! Transport a fitted particle wait into the two moving cut frames. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics QG.Scalar.Dynamics.Einstein

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

def responseChange (w : Field x) (f : Factors x) (S : Sectors x.H) (L : ℝ) (y p : Amp) :
    Unitary x.H x.H :=
  (cutFrame w L y).trans (Radiation.fittedFrame f S L 1 p).symm

/-- The clock comparison at the current strength and the ideal moving comparison
both pass from the particle frame to the two cut frames. -/
theorem response_scale_between (w : Field x) (f : Factors x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (hAssigned : Assigned x f)
    (s : ResponseScale) (T : ℝ) (y z p : ℕ → ℝ → Amp)
    (hp : ∀ᶠ n in atTop, ∀ᶠ h in 𝓝 (0 : ℝ), Amplitude (toAmp c (p n h)))
    (hTransport : ScaleTransport x.F.energy s
      (fun n => responseParticleStep f S (s.L n) T (p n 0)) (fun _ => responseFree x T))
    (hStart : ScaleMoving x.F.energy s
      (fun n h => responseChange w f S (s.L n) (y n h) (p n h)))
    (hEnd : ScaleMoving x.F.energy s
      (fun n h => responseChange w f S (s.L n) (z n h) (freeFlight T (p n h)))) :
    ScaleStep w (responseFreeWait f) s T y z := by
  let A (n : ℕ) (h : ℝ) := responseChange w f S (s.L n) (y n h) (p n h)
  let B (n : ℕ) (h : ℝ) := responseChange w f S (s.L n) (z n h) (freeFlight T (p n h))
  let D (V : ℕ → Unitary x.H x.H) (n : ℕ) (h : ℝ) := ((A n h).trans (V n)).trans (B n h).symm
  obtain ⟨hAt, hMoving⟩ := hTransport.between hStart hEnd
  have hActual (n : ℕ) :
      D (fun j => responseParticleStep f S (s.L j) T (p j 0)) n 0 =
        responseCutStep w x.wait (s.L n) T (y n 0) (z n 0) := by
    ext v
    simp only [D, A, B, responseChange, responseParticleStep, responseCutStep,
      LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_trans,
      LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.apply_symm_apply]
  have hIdeal : ∀ᶠ n in atTop, ∀ᶠ h in 𝓝 (0 : ℝ), D (fun _ => responseFree x T) n h =
      responseCutStep w (responseFreeWait f) (s.L n) T (y n h) (z n h) := by
    filter_upwards [s.large.eventually_gt_atTop (0 : ℝ), hp] with n hL hn
    filter_upwards [hn] with h hh
    rw [← responseFreeWait_fitted f S hF hAssigned hL T hh]
    ext v
    simp only [D, A, B, responseChange, responseCutStep, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.apply_symm_apply]
  exact ⟨hAt.congr (.of_forall hActual) (hIdeal.mono fun _ hn => hn.self_of_nhds),
    hMoving.congr hIdeal⟩

end QG.Scalar.Fields
