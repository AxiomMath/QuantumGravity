import QG.ScalarModel.BlackHoles.Stationary

/-! Volume V · Common destination embeddings, ordinary rotations and exceptional collective
contacts. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace IdleLaw

variable {s : Setting} (d : Mesh s)
abbrev Address := ℕ × ℕ × Word

def acceptable (m : ℕ) (a : Address) :=
  a.1 + index a.2.2 = m ∧ a.2.1 < dimension d a.1 ∧
    ∀ k ∈ a.2.2.support, 0 < k.2

def resident (m : ℕ) (I : Finset Bin) (ν : Word) (j : ℕ) :=
  part ν I ∧ index ν ≤ m ∧ j < residual d I (m-index ν)

structure Allocation (d : Mesh s) where
  I : ℕ → Finset Bin
  bands : ∀ m u, u ∈ I m ↔ listed d m u
  label : Finset Bin → ℕ → Word → ℕ → ℕ
  range : ∀ m l ν k, resident d l (I m) ν k →
    label (I m) l ν k < dimension d l
  disjoint : ∀ m l ν k σ j, resident d l (I m) ν k → resident d l (I m) σ j →
    label (I m) l ν k = label (I m) l σ j → ν = σ ∧ k = j

def emitted (s : Setting) (F : Barrier) (m : ℕ) (ν α : Word) :=
  if α ≤ ν then
    ν.prod fun i n =>
      let U := scattering F i.1 (mass s m * mass s i.2)
      Real.sqrt (n.choose (α i)) * U 1 0^(α i) * U 0 0^(n-α i)
  else 0

variable {d} (a : Allocation d)
def reaches (m : ℕ) (ν : Word) (j : ℕ) :=
  resident d m (a.I m) ν j ∧ 10*index ν ≤ m

def amplitude (F : Barrier) (m r : ℕ) (b : Address) :=
  if h : ∃ y : Word × ℕ, reaches a m y.1 y.2 ∧ a.label (a.I m) m y.1 y.2 = r then
    let y := Classical.choose h
    let α := b.2.2
    if b.2.1 = a.label (a.I m) b.1 (y.1-α) y.2 ∧ acceptable d m b then
      emitted s F m y.1 α
    else 0
  else 0

structure Gates (F : Barrier) (d : Mesh s) where
  slots : Allocation d
  mix : ∀ m, Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ
  one : ∀ m, (mix m).conjTranspose * mix m = 1
  C : Address → Address → ℂ
  symmetric : ∀ u v, C u v = C v u
  charge : ∀ m v, acceptable d m v → ∀ u, C u v ≠ 0 → acceptable d m u
  unitary : ∀ m v u, acceptable d m v → acceptable d m u →
    HasSum (fun b => conj (C b v)*C b u) (if v=u then 1 else 0)
  ground : C (0,0,0) (0,0,0) = 1
  positive : ∀ m, main d m ∨ lowRange d m → ∀ j : Fin (dimension d m), ∀ b : Address, b.2.2 ≠ 0 →
    C b (m,j.val,0) = ∑ r, amplitude slots F m r.val b * mix m r j
  last : ∀ m, boundary d m →
    ∃ endWord : Fin (dimension d m) ↪ Word, ∀ j, terminal d m (endWord j) ∧
      ‖C (0,0,endWord j) (m,j.val,0)‖^2 = allTrigger F m (endWord j) s ∧
      ∀ b, C b (m,j.val,0) ≠ 0 → b = (m,j.val,0) ∨ b = (0,0,endWord j)
  extend : ∀ m > 0, ¬main d m → ¬lowRange d m → ¬boundary d m →
    ∃ j < dimension d m, C (0,0,Finsupp.single (monopole,m) 1) (m,j,0) ≠ 0

variable (g : Gates F d)
def transition (m : ℕ) (α : Word) :=
  (∑ j : Fin (dimension d m), ∑ k : Fin (dimension d (m-index α)),
    ‖g.C (m-index α,k.val,α) (m,j.val,0)‖^2)/dimension d m

def conditional (m : ℕ) (ξ : ℝ) (α : Word) : ℝ :=
  let I := g.slots.I m
  if ξ ≤ 0 then if α = 0 then 1 else 0
  else if part α I then
    ∏ i ∈ I, let n := Γ F i.1.type i.1.degree (mass s m * mass s i.2) /
                        (Real.exp (ξ*mass s i.2)-1)
             (n/(1+n))^(α i)/(1+n)
  else 0

def traceLaw (m : ℕ) (δ : ℝ) :=
  let mix := fun ν => ∫ u, conditional g m u ν *
    Real.exp (-(u-2*d.rate*mass s m)^2/(4*d.rate))/Real.sqrt (4*Real.pi*d.rate)
  (∑' ν, ENNReal.ofReal |transition g m ν-mix ν|) ≤ ENNReal.ofReal (2*δ)
end IdleLaw

end BH
end QG.ScalarModel
