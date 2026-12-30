import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadArcBounds
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadArcFirst
import QG.Scalar.Dynamics.Einstein.Response.ResponseShareLinear
import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialMotion
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadResponseProfile

/-! The normalized first profile on the chosen signed physical arc. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory Einstein
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

/-- The normalized solved path converges in every energy norm to the
free flight of the initial linear profile, uniformly on the signed segment. -/
theorem broad_response_first {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    {y g : ℕ → ℝ → Amp} {t δ : ℝ} {u : Amp} {v : ℕ → Amp}
    (hs : SmallSignal L b) (hδ : 0 < δ) (hG : BroadTrialEstimate S trial)
    (hx : ResponseShareJet c S.design.windows δ S.blocks.a L b x u v)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (arc : BroadTrialArc S trial L b x B y g t)
    (tangent : BroadTrialTangent S trial L B y t) :
    ∀ m, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) t,
      xNorm m ((b n)⁻¹ • y n s - freeFlight s (toEnergy c u)) ≤ ε := by
  obtain ⟨U₁, Q, h, _⟩ := tangent
  obtain ⟨hF, hStart, _, hAt, hDeriv, hB⟩ :=
    broad_arc_dynamics S trial hs hG hFloor hLive arc h
  have hu : SmoothEnergy (toEnergy c u) :=
    fun m => (newton_energy_label c m hx.linear.1 (hx.linear.2 (m + 1))).1
  have hy : ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) t, SmoothEnergy (y n s) :=
    hAt.mono fun _ hn s hs => (hn s hs).1
  exact broad_response_profile hs hδ S.blocks.a_pos hu hy
    (broad_arc_first (broad_share_cost S.design.windows δ S.blocks.a L b)
      hStart hx.first hF hDeriv hB)

end QG.Scalar.Dynamics.Radiation
