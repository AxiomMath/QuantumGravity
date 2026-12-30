import QG.Scalar.Scattering.Trees.Expansion.FastTreeTrace
import QG.Scalar.Scattering.Trees.Expansion.FastTreeBranch
import QG.Scalar.Scattering.Trees.Expansion.FastTreeIntegral

/-! Order the children by their chronological labels for the geometry,
and in the order read by the kernel for its value. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields

def fastTreeStart : Fin 2 → Fin 7 := ![0,1]

structure FastTreeEvent where
  node : FastTreeNode
  arrow : FastTreeArrow
  reverse : Bool

namespace FastTreeEvent
variable (e : FastTreeEvent)

def first := if e.reverse then e.node.snd else e.node.fst
def second := if e.reverse then e.node.fst else e.node.snd

def Even (s : Spins 7) := fastTreeEven (s e.node.fst) (s e.node.snd) (s e.node.parent)

def value (c : Constants) (D : RareGapCut) (j : ℕ) (s : Spins 7) (g : Shell 7) : ℂ :=
  let v := e.arrow.vertex.kernel c (lateShear c).cut D j
    (s e.first) (s e.second) (s e.node.parent) (g e.first,g e.second)
  if e.arrow.adjoint then conj v else v

end FastTreeEvent

def fastTreeConserves (H : List FastTreeEvent) (g : Shell 7) : Prop :=
  ∀ e ∈ H, g e.node.fst + g e.node.snd = g e.node.parent

/-- Read the component word as a product of two leaves and the middle,
using the same relabelling for the external slots and all momenta. -/
def FastTreePresentation (H : List FastTreeEvent) (s : Spins 7) (l : Fin 3 → Fin 7) : Prop :=
  ∃ (L : FastTreeLayout) (π : Fin 7 → Fin 7) (t : Spins 7)
    (X Y Z : FastTreeArrow) (σ : Equiv.Perm (Fin 2)) (τ : Equiv.Perm (Fin 3)),
    L.Fits t ∧ Function.Injective π ∧ t ∘ π = s ∧
    L.input ∘ σ = π ∘ fastTreeStart ∧ L.output ∘ τ = π ∘ l ∧
    (∀ k, fastTreeConserves H (fun i => fastTreeMomentum L.neg (π i) k)) ∧
    ∀ c D j k, L.product c (lateShear c).cut D t X Y Z j 1 k =
      (H.map fun e => e.value c D j s (fun i => fastTreeMomentum L.neg (π i) k)).prod

/-- At a tensor triple the single join leaves one integration variable.
The relative free flight is read on C, the live set at the clock. -/
def FastTreeFlat (c : Constants) (D : RareGapCut) (r t : ℕ → ℝ) (U : ℕ → Sector 2)
    (i : Spins 3) (v : ℕ → Shell 3 → ℂ) : Prop :=
  ∃ (H : List FastTreeEvent) (s : Spins 7) (l : Fin 3 → Fin 7) (d : Fin 7)
    (C : Finset (Fin 7)) (f : ℕ → Shell 3 → Space3 → ℂ),
    FastTreeTrace 7 (Finset.univ.image l) ∅ (H.map FastTreeEvent.node) ∧
    H.length = 3 ∧ Function.Injective l ∧ s ∘ l = i ∧ s 0 = sc ∧ s 1 = sc ∧
    (∀ e ∈ H, e.Even s) ∧
    (∀ e ∈ H, e.node.fst < e.node.parent → d = e.node.fst ∨ d = e.node.snd) ∧
    (∀ j k, v j k = ∫ p, f j k p) ∧
    ∀ j g, fastTreeConserves H g →
      f j (g ∘ l) (g d) =
        (H.map fun e => e.value c D j s g).prod *
        cis (-((t j - r j) * ∑ i ∈ C, ‖g i‖)) *
        labTimedSector (r j) (U j) (g ∘ fastTreeStart) (s ∘ fastTreeStart)

end QG.Scalar.Scattering
