import QG.Scalar.Scattering.Trees.Expansion.FastTreeDecay

/-! A single term of a fixed component after expanding all spin sums.
There is one freely timed intermediate state. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields

def fastTreeEven (x y d : Component) : Prop :=
  ((if x = sc then 1 else 0 : ℕ) + (if y = sc then 1 else 0) +
    (if d = sc then 1 else 0)) % 2 = 0

/-- Fixed-spin paths through the ordered sectors. The flag records
whether the intermediate date has already been inserted. -/
inductive FastTreeBranchFrom {slots : ℕ} (startSpin : Spins slots → Prop) (c : Constants) (D : RareGapCut)
    (r s : ℕ → ℝ) (U : ℕ → Sector slots) :
    ℕ → Bool → {m : ℕ} → Spins m → (ℕ → Shell m → ℂ) → Prop where
  | start (i : Spins slots) (hi : startSpin i) :
      FastTreeBranchFrom startSpin c D r s U 0 false i (fun j k => labTimedSector (r j) (U j) k i)
  | perm {n m : ℕ} {b : Bool} {i : Spins m} {v : ℕ → Shell m → ℂ}
      (h : FastTreeBranchFrom startSpin c D r s U n b i v) (σ : Equiv.Perm (Fin m)) :
      FastTreeBranchFrom startSpin c D r s U n b (i ∘ σ.symm) (fun j k => v j (k ∘ σ))
  | clock {n m : ℕ} {i : Spins m} {v : ℕ → Shell m → ℂ}
      (h : FastTreeBranchFrom startSpin c D r s U n false i v) :
      FastTreeBranchFrom startSpin c D r s U n true i (fun j k => cis (-((s j-r j) * (total k).1)) * v j k)
  | split {n m : ℕ} {b : Bool} {i : Spins m} {v : ℕ → Shell (m+1) → ℂ}
      {x y d : Component} (h : FastTreeBranchFrom startSpin c D r s U n b (Fin.cons d i) v)
      (V : FastTreeVertex) (he : fastTreeEven x y d) :
      FastTreeBranchFrom startSpin c D r s U (n+1) b (Fin.cons x (Fin.cons y i))
        (fun j k => V.kernel c (lateShear c).cut D j x y d (k 0,k 1) * v j (fastTreeIncident k))
  | join {n m : ℕ} {b : Bool} {i : Spins m} {v : ℕ → Shell (m+2) → ℂ}
      {x y d : Component} (h : FastTreeBranchFrom startSpin c D r s U n b (Fin.cons x (Fin.cons y i)) v)
      (V : FastTreeVertex) (he : fastTreeEven x y d) :
      FastTreeBranchFrom startSpin c D r s U (n+1) b (Fin.cons d i)
        (fun j k => ∫ p : Space3, conj (V.kernel c (lateShear c).cut D j x y d (p,k 0 - p)) *
          v j (fastTreeDaughters k p))

/-- Scalar incident pairs in the five-leg application. -/
abbrev FastTreeBranch := FastTreeBranchFrom (slots := 2) (fun i => ∀ l, i l = sc)

end QG.Scalar.Scattering
