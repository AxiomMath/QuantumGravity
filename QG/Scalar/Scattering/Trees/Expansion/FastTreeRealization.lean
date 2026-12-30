import QG.Scalar.Scattering.Trees.Expansion.FastTreeVertex
import QG.Scalar.Scattering.Products.OrderedPower

/-! Interface of the physical cubic operators with their incident
and daughter coordinates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open Boson Boson.TensorTests Fields

namespace FastTreeVertex

/-- The one-to-two unsymmetrized row, with the operator-dependent
constant factored out. -/
def row (V : FastTreeVertex) (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (j : ℕ) (v : Sector 1) (k : Shell 2) (b : Spins 2) : ℂ :=
  ∑ d : Component, V.value c cut D j 1 (b 0) (b 1) d (k 0,k 1) *
    v (fun _ => k 0 + k 1) (fun _ => d)

/-- The only part of a bounded operator seen by an upward block. -/
def Realizes (V : FastTreeVertex) {H : Hilbert} (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (j : ℕ) (β : ℂ) (B : Op H) : Prop :=
  ∀ v, S.wave 2 (B (orderedCount S 1 v)) =ᵐ[volume]
    β • symmetrize (V.row c cut D j (S.wave 1 v))

end FastTreeVertex

end QG.Scalar.Scattering
