import QG.Scalar.Scattering.Trees.Expansion.FastTreeChannel

/-! Chronological labels for the three-operation diagrams. Slots
zero and one are incident. Each event appends its new lines.
A split lists the continuing scalar first whenever one is present.
A join lists the two scalars in order of creation. The actual
daughter order is retained separately in the coefficient. -/

noncomputable section
namespace QG.Scalar.Scattering

/-- The three chronological edge numbers of a vertex. -/
structure FastTreeNode where
  fst : Fin 7
  snd : Fin 7
  parent : Fin 7
  deriving DecidableEq

def fastTreeNext (n : ℕ) := Fin.ofNat 7 n

/-- Number of edges used, active labels, active scalars and events
in reverse chronological order. -/
inductive FastTreeTrace :
    ℕ → Finset (Fin 7) → Finset (Fin 7) → List FastTreeNode → Prop where
  | start : FastTreeTrace 2 {0,1} {0,1} []
  | split {n A S H} (h : FastTreeTrace n A S H) {d} (hd : d ∈ A) :
      FastTreeTrace (n+2)
        (insert (fastTreeNext n) (insert (fastTreeNext (n+1)) (A.erase d)))
        (if d ∈ S then insert (fastTreeNext n) (S.erase d) else S)
        (⟨fastTreeNext n,fastTreeNext (n+1),d⟩ :: H)
  | join {n A S H} (h : FastTreeTrace n A S H) {x y : Fin 7}
      (hxy : x < y) (hs : S = {x,y}) :
      FastTreeTrace (n+1) (insert (fastTreeNext n) ((A.erase x).erase y)) ∅
        (⟨x,y,fastTreeNext n⟩ :: H)

def FastTreeNode.Maps (B : FastTreeNode) (π : Fin 7 → Fin 7) (F : FastTreeFork) : Prop :=
  π B.parent = F.parent ∧ ((π B.fst = F.fst ∧ π B.snd = F.snd) ∨
    (π B.fst = F.snd ∧ π B.snd = F.fst))

/-- The chronological labels may be relabelled as a single connected
layout with two internal edges. -/
def FastTreeTrace.Realized (A : Finset (Fin 7)) (H : List FastTreeNode) : Prop :=
  ∃ (L : FastTreeLayout) (π : Fin 7 → Fin 7), L.Channel ∧ Function.Injective π ∧
    ({0,1} : Finset (Fin 7)).image π = L.incoming ∧ A.image π = L.outgoing ∧
    ∃ a b d : FastTreeNode, H.Perm [a,b,d] ∧ a.Maps π L.left ∧
      b.Maps π L.right ∧ d.Maps π L.middle

end QG.Scalar.Scattering
