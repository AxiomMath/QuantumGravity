import QG.Scalar.Fields.Newton.Activation.HighExteriorRead
import QG.Scalar.Integration.Propagation.RegisteredConeTolerance
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalEdge
import QG.Scalar.Geometry.Flow.CommutatorBound

/-! `sp:II:qu:cone`. State the weak jet bound before any ordered trial, testing the
frequency cutoff on physical representatives. Only the common radial tapers enter the seven
readings. -/

noncomputable section
open scoped Polynomial

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Scattering Fields QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredContinuation (coneJetPrice)
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private softLambda softGamma softAngle from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier
open private newtonGuardDenominator from QG.Scalar.Fields.Newton.Activation.NewtonGuardSmooth

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private abbrev E := ↥freeSpace

private def correction {c : Constants} {M : UpperMesh} (d : Design c M)
    (i : ℕ) {L : ℝ} (hL : 0 < L) (a ε : ℝ) (z : E) : ℝ :=
  let v (k : Fin 7) := newtonStrongReading hL (show 0 < scale i by unfold scale; positivity)
    (show 0 ≤ max 1 (newtonTaperPrice (d.windows.stage (scale i)) / c.mass) from
      zero_le_one.trans (le_max_left _ _))
    ((high_exterior_read_legs d trialProfiles i).1 k.succ)
    ((high_exterior_read_legs d trialProfiles i).2 k.succ) z
  let deficit := v 2 ^ 2 - (v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2)
  softLambda a (v 1) ^ 2 * Real.sin (softAngle (v 3 / newtonGuardDenominator a (v 2))) ^ 2 *
    (softGamma (deficit / ε) ^ 2 - 1)

/-- One cutoff and one C³ price for every laboratory dilation of
the physical first edge in the prescribed range. -/
def ApertureBound (c : Constants) (a : ℝ) {j : ℕ} (hj : 3 ≤ j)
    {b : ℝ} (hb : 0 < b) (hbj : b ≤ (j:ℝ)^18) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (p : ℝ[X]) (ε : ℝ) : Prop :=
  64 * ε ≤ a^2 ∧ trialOrderedHeight b * (4 * ε) ≤ a^2 ∧
  ∃ N : ℕ, (1 ≤ N ∧ 2 * c.length * ((j:ℝ) + Real.exp ((j:ℝ)^4)) ≤ N) ∧
    ∀ {M : UpperMesh} (d : Design c M) (i : ℕ), d.windows.stage (scale i) = j →
    ∀ {L : ℝ} (hL : 0 < L), L / scale i ≤ (4*c.length^2/c.mass/(a/8))*(j:ℝ)^2 →
    let U := newtonPhaseDilation (div_pos hL (show 0 < scale i by unfold scale; positivity))
    let g := fun z => correction d i hL a ε z *
      p.eval (newtonPhysicalEdge c a hj hb hbj hℓ (U z) 1).1
    (∀ {y : Amp} (hy : X 2 y),
      g (trialStrongPoint (cutoff_order_bound N hy).1) = g (trialStrongPoint hy)) ∧
    ∀ x, weakNorm x ≤ 1 → ∀ k ≤ 3, ∀ v : Fin k → E, (∀ l, weakNorm (v l) ≤ 1) →
      |iteratedFDeriv ℝ k g x v| ≤ coneJetPrice j * ((1+(N:ℝ))^(2*j))⁻¹

end QG.Scalar.Dynamics.Einstein
