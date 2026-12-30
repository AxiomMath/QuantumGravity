import QG.Scalar.Dynamics.Einstein.Opening.ColumnPrice
import QG.Scalar.Fields.Transfers.MovingNormalCore

/-! The two estimates needed for the correction in the signed moving frame. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition Fields QG.Spectral
open Einstein (JointColumn)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ}

/-- A coefficient of the ordered expansion sends every joint column
in the common domain to a joint column. -/
def BroadControlled (E : Spectrum H) (L : ℕ → ℝ)
    (T : ℕ → Module.End ℂ (movingEnergyCore E)) : Prop :=
  ∀ v : ℕ → movingEnergyCore E, JointColumn E L (fun n => (v n).1) →
    JointColumn E L (fun n => (T n (v n)).1)

/-- Arbitrary Hilbert accuracy with a joint column at each precision. -/
def BroadApproxColumn (E : Spectrum H) (L : ℕ → ℝ) (v : ℕ → H.E) : Prop :=
  ∀ p > (0:ℝ), ∃ u, JointColumn E L u ∧ ∀ᶠ n in atTop, ‖v n - u n‖ ≤ L n^(-p)

end QG.Scalar.Dynamics.Radiation
