import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadArcZeroResponse
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadArcZeroGradient
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadArcBounds
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadArcFirst
import QG.Scalar.Dynamics.Einstein.Response.ResponseShareLinear
import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialMotion

/-! The normalized response on a chosen signed arc with null initial profile. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory Einstein
open Canonical.BH.RegularFlow (coordinates)
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

/-- A null first profile gives zero response at the signed endpoint. -/
theorem broad_response_null (e : Canonical.Background (base c))
    {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    {y g : ℕ → ℝ → Amp} {t δ : ℝ} {u : Amp} {v : ℕ → Amp}
    (hs : SmallSignal L b) (hδ : 0 < δ) (hG : BroadTrialEstimate S trial)
    (hx : ResponseShareJet c S.design.windows δ S.blocks.a L b x u v)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (arc : BroadTrialArc S trial L b x B y g t)
    (tangent : BroadTrialTangent S trial L B y t) (hu : u =ᵐ[volume] 0) :
    Tendsto (fun n =>
      coordinates 0 (toEnergy c (((b n)^2)⁻¹ • (toAmp c (y n t) - freeFlight t (x n)))) -
        (1 - broadShare S.design.windows δ S.blocks.a (L n) (b n)) •
          (responseFlightSource (X := base c) e u t - responseDriftPart c (L n) u t)) atTop (𝓝 0) := by
  obtain ⟨U₁, Q, h, _⟩ := tangent
  obtain ⟨hF, hStart, hEnd, hAt, hDeriv, hB⟩ :=
    broad_arc_dynamics S trial hs hG hFloor hLive arc h
  have hFirst := broad_arc_first (broad_share_cost S.design.windows δ S.blocks.a L b)
    hStart hx.first hF hDeriv hB
  have hSmall := broad_arc_zero_gradient S trial hG (T := t) (y := y)
    (g := fun n s => (-Complex.I) • toAmp c (g n s)) hs hδ hu hFirst hAt
  exact broad_arc_zero_response_weighted (Y := base c) e
    (W := S.design.windows) (T := t) (z := fun n => toAmp c (y n t) - freeFlight t (x n))
    (F := fun n s => freeFlight (t-s) (toAmp c (y n s)))
    (v := fun n s => freeFlight (t-s) ((-1/c.hbar) • g n s))
    (G := fun n s => freeFlight (t-s) ((-Complex.I) • toAmp c (g n s)))
    hs hδ S.blocks.a_pos hx.linear.1 (hx.linear.2 3) hu hF hEnd hDeriv hSmall

end QG.Scalar.Dynamics.Radiation
