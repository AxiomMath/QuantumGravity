import QG.Scalar.Dynamics.Einstein.Rotations.RotationCut
import QG.Scalar.Dynamics.Einstein.MarkedWords.RegularOrbits

/-! Identifying the laboratory rotation frames with the regular cut. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open Scattering.RadialRegistration (base)
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false
set_option maxHeartbeats 950000

private theorem rotation_displacement {c : Constants} {l : ℝ} {x a : Amp}
    (hx : Amplitude x) (he : x =ᵐ[volume] a) :
    completedSectors.displacement (l • toAmp c (toEnergy c x)) =
      completedSectors.displacement (l • a) := by
  have hCanon := toAmp_toEnergy c x
  exact completedSectors.displacement_congr
    (line_valid ((amplitude_congr hCanon).mpr hx) l)
    (line_valid ((amplitude_congr he).mp hx) l) ((hCanon.trans he).const_smul l)

/-- The laboratory rotation uses the actual scaled shear label at entry
and the fitted displacement at exit. Its tangent is unchanged by these
identifications of the frames. -/
theorem RotationCut.regular_eventually {c : Constants} {L : ℕ → ℝ} (f : Factors (base c)) (A : Shear c)
    (hl : ∀ n, 0 < L n) {y p x q : ℕ → Amp}
    (hx : ∀ᶠ n in atTop, Amplitude (x n)) (hp : ∀ᶠ n in atTop, Amplitude (toAmp c (p n)))
    (hEntry : ∀ᶠ n in atTop, x n =ᵐ[volume] responseLargeKickCenterLabel A (hl n) (toAmp c (y n)))
    (hExit : ∀ᶠ n in atTop, toAmp c (p n) =ᵐ[volume] q n)
    (h : RotationCut c L (broadFrameLabel c L x) (broadFrameLabel c L q) (fun _ => f.regular)) :
    ∃ R, RotationLimit R ∧ RegularCut f A completedSectors hl y p R := by
  obtain ⟨R,hLimit,hCut⟩ := h
  have hChange : (fun n =>
      ((pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n)).trans f.regular).trans
        (pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L q n)).symm) =ᶠ[atTop]
      (fun n => regularChange f A completedSectors (hl n) (y n) (p n)) := by
    filter_upwards [hx,hp,hEntry,hExit] with n hx hp hEntry hExit
    let lab (U : Unitary completedHilbert completedHilbert) := U.trans (completedSectors.scaling (L n))
    have hIn : pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n) =
        lab (completedSectors.displacement (L n • responseLargeKickCenterLabel A (hl n) (toAmp c (y n)))) :=
      congrArg lab (rotation_displacement hx hEntry)
    have hFit := fittedDisplacement_eq_soft (x := base c) completedSectors (u := L n)
      (t := 1) one_ne_zero (p n)
    have hOut : pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L q n) =
        fittedDisplacement (x := base c) completedSectors (L n) 1 (p n) :=
      (congrArg lab (rotation_displacement ((amplitude_congr hExit).mp hp) hExit.symm)).trans hFit.symm
    apply LinearIsometryEquiv.ext
    intro v
    simp only [hIn, hOut, regularChange, newtonRegularFrame, lab, LinearIsometryEquiv.trans_apply]
    rfl
  obtain ⟨V,hV,hForward,hBackward,hExpand⟩ := hCut
  refine ⟨R,hLimit,⟨V,hV,hForward,hBackward,?_⟩,hLimit.1⟩
  intro v hv a ha
  obtain ⟨u,hu,hError⟩ := hExpand v hv a ha
  refine ⟨u,hu,?_⟩
  filter_upwards [hChange,hError] with n hn he
  change _ = regularChange f A completedSectors (hl n) (y n) (p n) at hn
  rwa [← hn]

theorem RotationCut.regular {c : Constants} {L : ℕ → ℝ} (f : Factors (base c)) (A : Shear c)
    (hl : ∀ n, 0 < L n) {y p x q : ℕ → Amp}
    (hx : ∀ n, Amplitude (x n)) (hp : ∀ n, Amplitude (toAmp c (p n)))
    (hEntry : ∀ n, x n =ᵐ[volume] responseLargeKickCenterLabel A (hl n) (toAmp c (y n)))
    (hExit : ∀ n, toAmp c (p n) =ᵐ[volume] q n)
    (h : RotationCut c L (broadFrameLabel c L x) (broadFrameLabel c L q) (fun _ => f.regular)) :
    ∃ R, RotationLimit R ∧ RegularCut f A completedSectors hl y p R :=
  h.regular_eventually f A hl (.of_forall hx) (.of_forall hp) (.of_forall hEntry) (.of_forall hExit)

end QG.Scalar.Dynamics.Einstein
