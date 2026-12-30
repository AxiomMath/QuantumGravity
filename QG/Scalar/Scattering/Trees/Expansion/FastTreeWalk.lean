import QG.Scalar.Scattering.Trees.Expansion.FastTreeRegular
import QG.Scalar.Scattering.Trees.Expansion.FastTreeL2

/-! Finite sums of ordered cubic operations. A single expression acts
at all scales and on a whole family of tests. The colours can select
a different finite prefix at each scale. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields

variable {ι : Type} {n m d : ℕ}

def fastTreeSpin (b : Spins m → ℂ) (v : Sector m) : Sector m :=
  fun k i => b i * v k i

def fastTreePerm (σ : Equiv.Perm (Fin m)) (v : Sector m) : Sector m :=
  fun k i => v (k ∘ σ) (i ∘ σ)

/-- A walk of degree d has d cubic operations in each summand.
The marks act on the external spins, and the Bose averages enter
through permutations between adjacent blocks. -/
inductive FastTreeWalk (c : Constants) (D : RareGapCut) (u : ℕ → ι → Sector n) :
    ℕ → {m : ℕ} → (ℕ → ι → Sector m) → Prop where
  | start : FastTreeWalk c D u 0 u
  | zero {m d : ℕ} : FastTreeWalk c D u d (fun _ _ => (0 : Sector m))
  | add {m d : ℕ} {v w : ℕ → ι → Sector m}
      (h : FastTreeWalk c D u d v) (g : FastTreeWalk c D u d w) :
      FastTreeWalk c D u d (fun j a => v j a + w j a)
  | spin {m d : ℕ} {v : ℕ → ι → Sector m} (h : FastTreeWalk c D u d v)
      (b : Spins m → ℂ) : FastTreeWalk c D u d (fun j a => fastTreeSpin b (v j a))
  | perm {m d : ℕ} {v : ℕ → ι → Sector m} (h : FastTreeWalk c D u d v)
      (σ : Equiv.Perm (Fin m)) : FastTreeWalk c D u d (fun j a => fastTreePerm σ (v j a))
  | split {m d : ℕ} {v : ℕ → ι → Sector (m+1)} (h : FastTreeWalk c D u d v)
      (V : FastTreeVertex) : FastTreeWalk c D u (d+1)
        (fun j a => fastTreeSplit (V.kernel c (lateShear c).cut D j) (v j a))
  | join {m d : ℕ} {v : ℕ → ι → Sector (m+2)} (h : FastTreeWalk c D u d v)
      (V : FastTreeVertex) : FastTreeWalk c D u (d+1)
        (fun j a => fastTreeJoin (V.kernel c (lateShear c).cut D j) (v j a))
  | congr {m d : ℕ} {v w : ℕ → ι → Sector m} (h : FastTreeWalk c D u d v)
      (he : ∀ j a, v j a =ᵐ[volume] w j a) : FastTreeWalk c D u d w

namespace FastTreeWalk

variable {c : Constants} {D : RareGapCut} {u : ℕ → ι → Sector n}
    {v : ℕ → ι → Sector m}

theorem l2 (h : FastTreeWalk c D u d v) (hu : ∀ j a, FastTreeL2 (u j a)) :
    ∀ j a, FastTreeL2 (v j a) := by
  induction h with
  | start => exact hu
  | zero => exact fun _ _ _ => MemLp.zero
  | add _ _ hf hg => exact fun j a i => (hf j a i).add (hg j a i)
  | spin _ b hf => exact fun j a i => (hf j a i).const_mul (b i)
  | perm _ σ hf =>
    exact fun j a i => (hf j a (i ∘ σ)).comp_measurePreserving (shell_perm_preserving σ)
  | split _ V hf =>
    exact fun j a => (V.regular c (lateShear c) D j).split (hf j a)
  | join _ V hf =>
    exact fun j a => (V.regular c (lateShear c) D j).join (hf j a)
  | congr _ he hf =>
    exact fun j a i => (hf j a i).ae_eq ((he j a).mono fun _ h => congrFun h i)

theorem smul (h : FastTreeWalk c D u d v) (z : ℂ) :
    FastTreeWalk c D u d (fun j a => z • v j a) :=
  h.spin (fun _ => z)

theorem sum {α : Type} (I : Finset α) {w : α → ℕ → ι → Sector m}
    (h : ∀ i ∈ I, FastTreeWalk c D u d (w i)) :
    FastTreeWalk c D u d (fun j a => ∑ i ∈ I, w i j a) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (zero (u := u) (c := c) (D := D) (d := d) (m := m))
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem symm (h : FastTreeWalk c D u d v) :
    FastTreeWalk c D u d (fun j a => symmetrize (v j a)) := by
  have hs := sum Finset.univ (w := fun σ j a => fastTreePerm σ (v j a)) (fun σ _ => h.perm σ)
  apply (hs.smul (m.factorial : ℂ)⁻¹).congr
  intro j a
  apply Eventually.of_forall
  intro k
  funext i
  simp only [symmetrize,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,fastTreePerm,div_eq_mul_inv]
  rw [mul_comm]

end FastTreeWalk

end QG.Scalar.Scattering
