import QG.Scalar.Integration.Placement.RelativeOrders

/-! First shifted energy graph at a vanishing physical endpoint. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel

set_option autoImplicit false

def VanishingGraph {H : Hilbert} (E : Spectrum H) (L : ℕ → ℝ) (u : ℕ → H.E) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, E.graphBound 1 (u n) (L n * ε)

end QG.Scalar.Dynamics.Einstein
