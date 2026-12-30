import QG.ScalarModel.BlackHoles.Access
import QG.ScalarModel.Canonical

/-! Five binary shares, whole-band correction, common pulse shapes and physical exchange with retained ports. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace Shares
abbrev Bit := Fin 2
abbrev String (n : ℕ) := Fin n → Bit

def pauli (p : Fin 4) (i j : Bit) : ℂ :=
  match p.val with
  | 0 => if i = j then 1 else 0
  | 1 => if i = j then 0 else 1
  | 2 => if i ≠ j then 0 else if i = 0 then 1 else -1
  | _ => if i = j then 0 else if i = 0 then -Complex.I else Complex.I

def operator {n : ℕ} (p : Fin n → Fin 4) : Op (Register (String n)) :=
  ∑ i, ∑ j, (∏ a, pauli (p a) (i a) (j a)) • mu i j

def stabilizers : Fin 4 → Fin 5 → Fin 4 :=
  ![![1,2,2,1,0], ![0,1,2,2,1], ![1,0,1,2,2], ![2,1,0,1,2]]

abbrev Encoder := Iso Qubit (Register (String 5))

def FiveCode (C : Encoder) : Prop :=
  (∀ v, v ∈ Set.range C ↔ ∀ i, operator (stabilizers i) v = v) ∧
  ∀ E : Mask, E.card = 2 → ∀ a b : String 5,
    let A := ∑ i, ∑ j,
      if (∀ k ∈ E, i k = a k ∧ j k = b k) ∧ (∀ k ∉ E, i k = j k)
      then mu i j else 0
    isometry C A = if ∀ k ∈ E, a k = b k then (1/4:ℝ) • 1 else 0

structure Scale (N : ℕ) where
  s : ℕ
  rows : ℕ
  cols : ℕ
  usable : 0 < s ∧ (s:ℝ) ≤ Real.log (2+N:ℝ) ∧ 0 < rows ∧ 0 < cols
  level : ℕ
  large : 14 ≤ level

variable {N : ℕ} (k : Scale N)
abbrev Scale.Places := Fin k.rows × Fin k.cols
abbrev Scale.Ports := k.Places × Fin k.s × Fin 5
abbrev Scale.Codewords := k.Ports → Bit
abbrev Scale.Data := k.Places → String (k.s/2)
abbrev Scale.Message := Register k.Data
def Scale.m := 5*k.s*k.rows*k.cols
def Scale.qubits := k.rows*k.cols*(k.s/2)

def Adequate (C : ℝ) :=
  (N:ℝ)/C ≤ k.rows ∧ (k.rows:ℝ) ≤ C*N ∧ (N:ℝ)^2/C ≤ k.cols*k.s ∧
  (k.cols:ℝ)*k.s ≤ C*N^2 ∧ k.level ≤ C

structure Code (C : Encoder) where
  outer : Iso (Register (String (k.s/2))) (Register (String k.s))
  distance : ∀ p : Fin k.s → Fin 4,
    let d := (Finset.univ.filter fun i => p i ≠ 0).card
    0 < d → d ≤ k.s/40 → isometry outer (operator p) = 0
  encode : Iso k.Message (Register k.Codewords)
  given : ∀ a b, ⟪ket b, encode (ket a)⟫_ℂ =
    ∏ j : k.Places, ∑ u : String k.s, ⟪ket u, outer (ket (a j))⟫_ℂ *
      ∏ l, ⟪ket (fun i => b (j,l,i)), C (ket (u l))⟫_ℂ

def letterCoeff (a : ℕ) (i : Bit) (n : ℕ) : ℝ :=
  if i = 0 then if n = a then 1 else 0
  else if n = 0 ∨ n = 2*a then (Real.sqrt 2)⁻¹ else 0

def pulse (h : ℝ → ℝ) (σ : ℝ) : Prop :=
  0 < σ ∧ (∀ n : ℕ, ContDiff ℝ n h) ∧ tsupport h ⊆ Set.Icc (-σ) σ ∧
    Function.Even h ∧ (∀ t, 0 ≤ h t) ∧ (∫ t, h t) = 9 * Real.pi / 2 ∧
    let f := fun t => cis (2 * ∫ u in -σ..t, h u)
    (∫ t in -σ..σ, f t) = 0 ∧ (∫ t in -σ..σ, ∫ u in -σ..t, f t * conj (f u)).im = 0

variable {c : Constants} {x : Realized c} {w : Field x} {k} {C : Encoder}

abbrev Key (k : Scale N) := Fin k.s × Option (Fin 5 × Fin k.rows)
abbrev RegisterIndex (k : Scale N) := (k.Ports → ℕ) × (Key k → Bool)

def EncodedStock (E : Code k C) {A : Hilbert} (T : Columns A (RegisterIndex k))
    (Φ : Pull k.Message A) :=
  IsChannel Φ ∧ ∃ v : T.rem.E, ‖v‖ = 1 ∧
    ∃ V : Iso k.Message A, Φ = isometry V ∧ ∀ i a z,
      ⟪T.V a z, V (ket i)⟫_ℂ =
        if a.2 = fun _ => true then
          ⟪z,v⟫_ℂ * ∑ b, ⟪ket b,E.encode (ket i)⟫_ℂ *
            (∏ j, letterCoeff k.level (b j) (a.1 j) : ℝ)
        else 0

def maskReplace {α : Type} (a b : α → ℕ) (D : Set α) (i : α) := if i ∈ D then b i else a i

def exchangeCut (P : Apparatus x) (T : OscFrame w k.Ports)
    (R : Columns P.equipment (RegisterIndex k)) (I : Finset k.Ports)
    (flag : Key k) (K : ℕ) (V : Op P.H) : Prop :=
  IsSelfAdjoint V ∧ ‖V‖ ≤ 1 ∧ ∀ a b y v u,
    let r := P.split.pair (T.V a v) (R.V (b,y) u)
    let a' := maskReplace a b I
    let b' := maskReplace b a I
    let y' := Function.update y flag (!y flag)
    V r = if (∑ j ∈ I, a j) ≤ K ∧ (∑ j ∈ I, b j) ≤ K
      then P.split.pair (T.V a' v) (R.V (b',y') u) else 0

theorem fiveIdentity (C : Encoder) (h : FiveCode C) (E : Mask) (hE : E.card = 2) :
    ∀ a b : String 5, isometry C
      (∑ i, ∑ j, if (∀ k ∈ E, i k = a k ∧ j k = b k) ∧ (∀ k ∉ E, i k = j k)
        then mu i j else 0) =
      if ∀ k ∈ E, a k = b k then (1/4:ℝ) • 1 else 0 :=
  h.2 E hE

end Shares
end QG.ScalarModel
