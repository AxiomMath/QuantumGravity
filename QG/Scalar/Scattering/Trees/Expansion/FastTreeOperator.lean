import QG.Scalar.Scattering.Trees.Expansion.FastTreeRealization

/-! The ordered creation and contraction formulas with arbitrary
spectators. Here the daughter order is retained. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open Boson Boson.TensorTests Fields

/-- Component rows before symmetrizing the daughter pair. -/
abbrev FastTreeKernel := Component → Component → Component → Space3 × Space3 → ℂ

def FastTreeVertex.kernel (V : FastTreeVertex) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (j : ℕ) : FastTreeKernel := V.value c cut D j 1

/-- These bounds are needed at fixed cutoff only. Uniformity in the
number of shells is obtained later on the full connected tree. -/
structure FastTreeRegular (K : FastTreeKernel) : Prop where
  measurable : ∀ x y d, AEMeasurable (K x y d) volume
  bound : ∀ x y d, ∃ M : Space3 → ℝ, MemLp M 2 volume ∧
    ∀ᵐ z ∂volume, ‖K x y d z‖ ≤ M z.1
  parent : ∀ x y, ∀ᵐ z ∂volume, Screen (z.1 + z.2) (fun d => conj (K x y d z))

def FastTreeL2 {n : ℕ} (u : Sector n) : Prop :=
  ∀ i, MemLp (fun k => u k i) 2 volume

/-- Momentum of the parent followed by the spectator list. -/
def fastTreeIncident {m : ℕ} (k : Shell (m+2)) : Shell (m+1) :=
  Fin.cons (k 0 + k 1) (Fin.tail (Fin.tail k))

/-- Read the first daughter at fixed parent and spectator momenta. -/
def fastTreeDaughters {m : ℕ} (k : Shell (m+1)) (p : Space3) : Shell (m+2) :=
  Fin.cons p (Fin.cons (k 0 - p) (Fin.tail k))

def fastTreeSplit (K : FastTreeKernel) {m : ℕ} (u : Sector (m+1)) : Sector (m+2) :=
  fun k i => ∑ d : Component, K (i 0) (i 1) d (k 0,k 1) *
    u (fastTreeIncident k) (Fin.cons d (Fin.tail (Fin.tail i)))

def fastTreeJoin (K : FastTreeKernel) {m : ℕ} (u : Sector (m+2)) : Sector (m+1) :=
  fun k i => ∑ x : Component, ∑ y : Component, ∫ p : Space3,
    conj (K x y (i 0) (p,k 0 - p)) * u (fastTreeDaughters k p) (Fin.cons x (Fin.cons y (Fin.tail i)))

end QG.Scalar.Scattering
