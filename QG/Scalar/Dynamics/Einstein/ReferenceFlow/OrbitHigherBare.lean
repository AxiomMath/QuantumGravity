import QG.Scalar.Fields.Newton.Readings.HighTrialRow
import QG.Scalar.Fields.Newton.Readings.HighPhaseRow

/-! The actual signed row and the scalar with its physical
activation removed on a plateau. The sine stays in both copies. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private phase_guard from QG.Scalar.Fields.Newton.Readings.HighPhaseRow

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private abbrev E := ↥freeSpace

variable {c : Constants} {M : UpperMesh} {a C₀ : ℝ} {x : Realized c}
    {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- Omit just the activation. The two physical copies, height,
bias, finite saturation, reserve and slack are all retained. -/
def orbitHigherBare {L : ℝ} (hL : 0 < L) (i : ℕ) (z : E) : ℝ :=
  if hi : m ≤ i then
    let j := d.windows.stage (scale i)
    let hj := (P.onset i hi).choose
    let W := P.words ⟨j,hj⟩
    let pair := highPhysicalPair d A.profiles a i hL (P.start.trans hj) (P.lower j hj)
      (P.upper j hj) (P.widths j hj) W.saturation W.slack
    movingOrderedWaitTaylorMassProfile c a (L/scale i * strongFree z)^2 *
      (scale i / L * pair z)
  else 0

theorem orbit_higher_agree {L : ℝ} (hL : 0 < L) {i : ℕ} (hi : m ≤ i)
    {z : Amp} (hz : X 2 (toEnergy c z))
    (h : movingOrderedWaitTaylorMassProfile c a (L / scale i * strongFree (trialStrongPoint hz)) = 0 ∨
      newtonActivationValue d A.profiles a i (trialOrderedExteriorTaper d.windows i) z L = 1) :
    highTrialRow d P hL i (trialStrongPoint hz) = orbitHigherBare d P hL i (trialStrongPoint hz) := by
  let hj := (P.onset i hi).choose
  have hGuard := (phase_guard d A.profiles A.a_pos (Subset.refl _) (P.start.trans hj) hL).2 hz
  rw [high_trial_row_eq d P hL hi hj,orbitHigherBare,dite_eq_left hi,highPhysicalRow]
  dsimp only at hGuard ⊢
  rw [hGuard]
  rcases h with h | h <;> simp only [h,one_pow,mul_one,zero_pow (by decide : 2 ≠ 0),zero_mul]

end QG.Scalar.Dynamics.Einstein
