import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInput
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleSupport

/-! Signed classical paths of the unprofiled cubic on the shrinking
part of the opening. The same trajectory will be used for the
translated generator and the limit of its exit. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_spec profile_edges Scheduled)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {N j₀ : ℕ} {W : Windows}

/-- The ODE holds eventually on the whole interval in every label
norm. The initial representative is fixed even at the unused indices. -/
structure MiddleArc (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (I : ℕ → Finset ℕ) (L b : ℕ → ℝ) (x : ℕ → Amp) (f : ℕ → ℝ → Amp) : Prop where
  entry : MiddleInput b x
  start : ∀ n, f n 0 = x n
  valid : ∀ n t, Amplitude (f n t)
  weighted : ∀ n t m, Amplitude (weightAmp (labelWeight m) (f n t))
  motion : ∀ᶠ n in atTop, ∃ hL : 1 ≤ L n, ∀ t ∈ Icc (-1:ℝ) 1, ∀ m,
    HasDerivAt (fun u => ampLp (weightAmp (labelWeight m) (L n • f n u)))
      (ampLp (weightAmp (labelWeight m) (middleSpeed C w (I n) hL (valid n t)))) t
  drift : ∀ m, ∀ δ > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc (-1:ℝ) 1,
    normAmp (weightAmp (labelWeight m) (f n t - x n)) ≤ δ*b n

variable {C : WickVertexCubeFamily N} {w : SplittingWindows N c} {I : ℕ → Finset ℕ}
    {L b : ℕ → ℝ} {x : ℕ → Amp} {f : ℕ → ℝ → Amp}

open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

/-- The bound applies also at an arbitrary varying sequence of times. -/
theorem MiddleArc.input (h : MiddleArc C w I L b x f) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {s : ℕ → ℝ} (hs : ∀ n, s n ∈ Icc (-1:ℝ) 1) :
    MiddleInput (b ∘ φ) (fun n => f (φ n) (s n)) := by
  refine ⟨fun n => h.valid _ _,fun n => h.weighted _ _,?_⟩
  intro m
  obtain ⟨D,hD,hIn⟩ := h.entry.size m
  refine ⟨1+D,by positivity,?_⟩
  filter_upwards [hφ.eventually hIn,hφ.eventually (h.drift m 1 one_pos)] with n hn hd
  have hW := h.weighted (φ n) (s n) m
  have hx := h.entry.weighted (φ n) m
  have hΔ := hd (s n) (hs n)
  rw [weightAmp_sub] at hΔ
  have hSum := normAmp_add_bound (amplitude_sub hW hx) hx
  rw [sub_add_cancel] at hSum
  rw [Function.comp_apply,add_mul]
  exact hSum.trans (add_le_add hΔ hn)

theorem MiddleArc.exit (h : MiddleArc C w I L b x f) {s : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) :
    MiddleInput b (fun n => f n s) :=
  h.input tendsto_id (fun _ => hs)

end QG.Scalar.Dynamics.Einstein
