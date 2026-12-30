import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseTurn
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseUndo
import QG.Scalar.Dynamics.Einstein.Rotations.RotationCuts

/-! The inner cuts from their two signed turns. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson
open QG.Canonical.BH.RegularFlow (coordinates)
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {A : Shear c} {S : Sectors x.H}
    {U : Unitary x.H x.H} {L b : ℕ → ℝ} {a g y p : ℕ → ℝ → Amp}

theorem ResponseTurn.forward (h : ResponseTurn x S U L a g)
    (hZero : ∀ᶠ n in atTop, b n = 0 → ∃ C : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖coordinates 0 (p n t) - coordinates 0 (y n t)‖ ≤ C * t^2)
    (hValid : ∀ᶠ n in atTop, ∀ᶠ t in 𝓝 (0 : ℝ), Amplitude (a n t) ∧ Amplitude (g n t))
    (ha : ∀ᶠ n in atTop, ∀ᶠ t in 𝓝 (0 : ℝ),
      a n t =ᵐ[volume] scaleKickCentre A (L n) (toAmp c (y n t)))
    (hg : ∀ᶠ n in atTop, ∀ᶠ t in 𝓝 (0 : ℝ), g n t =ᵐ[volume] toAmp c (p n t)) :
    ResponseInnerCut x A S U L b y p :=
  ⟨hZero, h.congr hValid ha hg⟩

theorem ResponseTurn.backward (h : ResponseTurn x S U.symm L a g)
    (hZero : ∀ᶠ n in atTop, b n = 0 → ∃ C : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖coordinates 0 (p n t) - coordinates 0 (y n t)‖ ≤ C * t^2)
    (hValid : ∀ᶠ n in atTop, ∀ᶠ t in 𝓝 (0 : ℝ), Amplitude (a n t) ∧ Amplitude (g n t))
    (ha : ∀ᶠ n in atTop, ∀ᶠ t in 𝓝 (0 : ℝ), a n t =ᵐ[volume] toAmp c (p n t))
    (hg : ∀ᶠ n in atTop, ∀ᶠ t in 𝓝 (0 : ℝ),
      toAmp c (y n t) =ᵐ[volume] responseUndo A (L n) (g n t)) :
    ResponseInnerCut x A S U L b y p := by
  refine ⟨hZero, fun R hL hR => ?_⟩
  have hInverse : ResponseTurn x S U L g a := by
    simpa only [LinearIsometryEquiv.symm_symm] using h.inverse
  have hValid' : ∀ᶠ n in atTop, ∀ᶠ t in 𝓝 (0 : ℝ), Amplitude (g n t) ∧ Amplitude (a n t) :=
    hValid.mono fun _ hn => hn.mono fun _ ht => ht.symm
  have hCentre : ∀ᶠ n in atTop, ∀ᶠ t in 𝓝 (0 : ℝ),
      g n t =ᵐ[volume] scaleKickCentre A (L n) (toAmp c (y n t)) := by
    filter_upwards [hL.eventually_gt_atTop 0, hValid, hg] with n hn hv hg
    filter_upwards [hv, hg] with t hv hg
    have hKick : Amplitude (scaleKickCentre A (L n) (g n t)) := by
      rw [scaleKickCentre, dite_eq_left hn, responseLargeKickCenterLabel]
      exact amplitude_add hv.2 (amplitude_smul _ (config_valid _))
    have hUndo : Amplitude (responseUndo A (L n) (g n t)) :=
      amplitude_sub hv.2 (amplitude_sub hKick hv.2)
    have hy := (amplitude_congr hg).mpr hUndo
    have hMatch := (scale_kick_congr A hn hy hUndo hg).1
    rw [scale_kick_undo A hn hv.2] at hMatch
    exact hMatch.symm
  exact (hInverse.congr hValid' hCentre ha) R hL hR

end QG.Scalar.Fields
