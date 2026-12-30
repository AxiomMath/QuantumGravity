import QG.Scalar.Fields.Newton.Readings.HighArcAt
import QG.Scalar.Fields.Newton.Evolution.HighLiveJet

/-! Data along the signed trial segment at a shrinking entry. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open Scattering.RadialRegistration (base before)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

/-- The signed classical arc uses one fixed incident bank. Dates outside
the segment allow the two-sided label derivatives at both endpoints. -/
structure BroadTrialArc (L b : ℕ → ℝ) (x : ℕ → Amp)
    (B : ℕ → Finset ℕ) (y g : ℕ → ℝ → Amp) (t : ℝ) : Prop where
  entry : ∀ s : ℕ → ℝ, BroadEntry c L b (fun n => toAmp c (y n (s n)))
  path : ∀ᶠ n in atTop, ∀ s,
    SmoothEnergy (y n s) ∧ Amplitude (toAmp c (y n s)) ∧
      L n*xNorm 0 (y n s)^2 ∈ Icc (31/32*(L n*xNorm 0 (toEnergy c (x n))^2))
        (33/32*(L n*xNorm 0 (toEnergy c (x n))^2))
  continuous : ∀ᶠ n in atTop,
    Continuous (fun s => ampLp (toAmp c (y n s))) ∧
      ∀ p, Continuous (fun s => ampLp (weightAmp (labelWeight p) (toAmp c (y n s))))
  initial : ∀ᶠ n in atTop, y n 0 = toEnergy c (x n)
  equation : ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, HighArcAt c (L n) (y n)
    (fun f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) q (g n q)

end QG.Scalar.Dynamics.Radiation
