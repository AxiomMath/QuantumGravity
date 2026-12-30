import QG.Scalar.Dynamics.Einstein.Response.ResponseHistoryAdvance
import QG.Scalar.Dynamics.Einstein.Response.ResponseEntryTrack
import QG.Scalar.Dynamics.Einstein.Response.ResponseEntryFitted

/-! All signed histories at the actual small signal. The same
prefix induction works with either scale estimate for the fit. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Dynamics.Radiation
open Canonical.BH.RegularFlow
open QG.Scalar.Geometry (coordinates_zero)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open private toEnergy_zero from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {X : Realized c} {N j₀ : ℕ} {W : Canonical.RadialDelay.Windows}
    {w : SplittingWindows N c} {L b : ℕ → ℝ}

theorem response_track_of_jets (f : Field X) (e : Canonical.Background X)
    (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w) (hc : ResponsePulseLimit e C w)
    (hs : SmallSignal L b) (Jet : (ℕ → Amp) → Amp → (ℕ → Amp) → Prop)
    (hzero : Jet 0 0 0)
    (hEntry : ∀ {x u v}, Jet x u v → BroadEntry c L b x)
    (hLinear : ∀ {x u v}, Jet x u v → Amplitude u ∧ ∀ m, Amplitude (weightAmp (labelWeight m) u))
    (hQuadratic : ∀ {x u v}, Jet x u v → ∀ n, ScalarModel.X 0 (toEnergy c (v n)))
    (hFit : ∀ {x u v}, Jet x u v → ∀ d : History, coordinates 0 (toEnergy c u) =
        deriv (fun t => coordinates 0 (Canonical.follow e (scaled t d))) 0 →
      Tendsto (fun n => coordinates 0 (toEnergy c (v n))) atTop
        (𝓝 ((1/2:ℝ) • iteratedDeriv 2 (fun t => coordinates 0 (Canonical.follow e (scaled t d))) 0)) →
      Tendsto (fun n => xNorm 0 (toEnergy c (x n) - Canonical.follow e (scaled (b n) d)) /
        (b n)^2) atTop (𝓝 0))
    (hNext : ∀ {x u v}, Jet x u v → ∀ z T, ResponseAdvance C w f L b Jet x u v z T) :
    ∀ d, ResponseBroadTrack f e L b d := by
  obtain ⟨G,hG,hGeq,hGid⟩ := vacuum_gradient_extension e
  let P (d : History) (x : ℕ → Amp) : Prop :=
    ∃ v, Jet x (responseLinear c d) v ∧ Tendsto (fun n => coordinates 0 (toEnergy c (v n)))
      atTop (𝓝 ((1/2:ℝ) • followSecondVariation G c d 0 0))
  refine response_track_of_steps f e P ?_ ?_ ?_
  · refine ⟨0,hzero,?_⟩
    simp only [Pi.zero_apply,toEnergy_zero,coordinates_zero,followSecondVariation,smul_zero]
    exact tendsto_const_nhds
  · rintro d x ⟨v,h,hv⟩
    refine ⟨hEntry h,hFit h d (response_linear_first e d) ?_⟩
    rw [scaled_history_second_variation e hG hGeq hGid]
    exact hv
  · rintro d x ⟨v,h,hv⟩ z T
    obtain ⟨y,q,hy,hStep,hError⟩ := hNext h z T
    refine ⟨y,⟨q,?_,?_⟩,hStep⟩
    · rw [response_linear_append]
      exact hy
    · exact response_history_advance e hG hGeq hGid C hw hc hs.1 d z T (hLinear h)
        (hQuadratic h) (hQuadratic hy) hv hError

end QG.Scalar.Fields
