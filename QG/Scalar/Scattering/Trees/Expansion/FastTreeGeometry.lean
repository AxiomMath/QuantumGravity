import QG.Scalar.Scattering.Trees.Expansion.FastTreePull
import QG.Scalar.Scattering.Trees.Expansion.FastTreePort

/-! Incidences of the connected three-cubic diagrams. The geometry
records only the information used in the absolute bounds and phases. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open Boson Boson.TensorTests Fields

/-- The sign refers to the orientation into the middle of the tree.
Indices 0, 1 are internal. The other five denote the external tests. -/
def fastTreeMomentum (neg : Fin 7 → Bool) (e : Fin 7) (k : Shell 4) : Space3 :=
  if neg e then -fastTreeLeg e k else fastTreeLeg e k

theorem fastTreeMomentum_norm (neg : Fin 7 → Bool) (e : Fin 7) (k : Shell 4) :
    ‖fastTreeMomentum neg e k‖ = ‖fastTreeLeg e k‖ := by
  unfold fastTreeMomentum
  split <;> simp

def fastTreePacket {n : ℕ} (neg : Fin 7 → Bool) (u : Fin n → Fin 7) (k : Shell 4) : Shell n :=
  fun i => fastTreeMomentum neg (u i) k

theorem fastTreePacket_measurable {n : ℕ} (neg : Fin 7 → Bool) (u : Fin n → Fin 7) :
    Measurable (fastTreePacket neg u) := by
  apply Measurable.of_eval
  intro i
  have h := (fastTreeLeg (u i)).continuous_of_finiteDimensional.measurable
  simp only [fastTreePacket,fastTreeMomentum]
  split
  · exact h.neg
  · exact h

/-- Incident edge numbers in daughter, daughter, parent order. -/
structure FastTreeFork where
  fst : Fin 7
  snd : Fin 7
  parent : Fin 7

namespace FastTreeFork
variable (F : FastTreeFork) (neg : Fin 7 → Bool)

def pair (k : Shell 4) : Space3 × Space3 :=
  (fastTreeMomentum neg F.fst k, fastTreeMomentum neg F.snd k)

structure Fits (u : Finset (Fin 7)) : Prop where
  distinct : F.fst ≠ F.snd
  fst : F.fst ∈ u
  snd : F.snd ∈ u
  parent : F.parent ∈ u
  total : ∀ k, (F.pair neg k).1 + (F.pair neg k).2 = fastTreeMomentum neg F.parent k

/-- A tensor daughter at an endpoint is an external leg. -/
def Leaf (s : Spins 7) : Prop :=
  (s F.fst ≠ sc → 2 ≤ F.fst) ∧ (s F.snd ≠ sc → 2 ≤ F.snd)

theorem pull (h : F.fst ≠ F.snd) :
    Measure.QuasiMeasurePreserving (F.pair neg) volume volume := by
  let ε (e : Fin 7) : ℝ := if neg e then -1 else 1
  have he (e) : ε e ≠ 0 := by unfold ε; split <;> norm_num
  have eq (e) (k) : ε e • fastTreeLeg e k = fastTreeMomentum neg e k := by
    simp [ε,fastTreeMomentum,ite_smul]
  unfold pair
  simpa only [eq] using fastTree_pull h (he F.fst) (he F.snd)

end FastTreeFork

/-- The geometry of the three rows before choosing the cuts, dates or
the orientation of the three operators in a pairing. -/
structure FastTreeLayout where
  neg : Fin 7 → Bool
  input : Fin 2 → Fin 7
  output : Fin 3 → Fin 7
  left : FastTreeFork
  right : FastTreeFork
  middle : FastTreeFork

namespace FastTreeLayout

variable (L : FastTreeLayout)

def incoming : Finset (Fin 7) := Finset.univ.image L.input

def outgoing : Finset (Fin 7) := Finset.univ.image L.output

structure Fits (s : Spins 7) : Prop where
  cover : ∀ e : Fin 7, 2 ≤ e → (e ∈ L.incoming ↔ e ∉ L.outgoing)
  left : L.left.Fits L.neg {0,2,3}
  right : L.right.Fits L.neg {1,4,5}
  middle : L.middle.Fits L.neg {0,1,6}
  first : L.left.Leaf s
  second : L.right.Leaf s

end FastTreeLayout

end QG.Scalar.Scattering
