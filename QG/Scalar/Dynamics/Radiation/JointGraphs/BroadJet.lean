import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadControlled

/-! The ordered expansion through second degree, on the common joint core. -/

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

/-- The quotient after subtracting the first three coefficients
has the same column bounds as the coefficients. -/
structure BroadJet (E : Spectrum H) (L : ℕ → ℝ)
    (P X B D : ℕ → Module.End ℂ (movingEnergyCore E)) : Prop where
  constant : BroadControlled E L X
  linear : BroadControlled E L B
  quadratic : BroadControlled E L D
  remainder : ∃ R : ℕ → Module.End ℂ (movingEnergyCore E), BroadControlled E L R ∧ ∀ᶠ n in atTop,
    P n = X n + (L n : ℂ)⁻¹ • B n + ((L n : ℂ)⁻¹)^2 • D n + ((L n : ℂ)⁻¹)^3 • R n

end QG.Scalar.Dynamics.Radiation
