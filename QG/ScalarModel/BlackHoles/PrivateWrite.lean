import QG.ScalarModel.BlackHoles.Cells

/-! Volume V · Coherent Schmidt register, physical access and bounded equal-price exchange.
-/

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

namespace Body

variable {n d : ℕ} {H K L : Hilbert}

def specifiedPrivacy (Φ : Pull H K) (M : Algebra K) (v : K.E) (δ : ℝ) :=
  IsChannel Φ ∧ ‖v‖ = 1 ∧
  ∀ m (ρ : Density (Idle H (Fin m))) (A : Fin m → Fin m → Op K),
    (∀ i j, A i j ∈ M) → matrixBound A →
    ‖∑ i, ∑ j, block ρ i j (Φ (A i j) - ev v (A i j) • 1)‖ ≤ δ

def halfDist (M : Algebra H) (u v : H.E) :=
  sSup {d | ∃ A ∈ M, ‖A‖ ≤ 1 ∧ d = ‖ev u A-ev v A‖/2}

def equator (w : Field x) (e : Background x) (S : History → Tangent)
    (r : ℝ) (M : Algebra x.H) :=
  ∃ b > (0:ℝ), ∃ (H : Harmonics) (D : Diamond e b 0) (C : ℝ) (V : Inverse H D false C),
    M = atMark w V S (r*c.length/b) 0 {F | completed D.B F} ∧
      inside x r ⊆ M ∧ M ⊆ commutant (outside x r)

def readsBoth (M : Algebra x.H) (P : Sides x R)
    (a : Iso (Dits n) P.O) (b : Iso (Register (Fin n × Fin d)) P.Z)
    (wgt : Fin n → ℝ) (δ : ℝ) :=
  ∃ D : Channel x.H (Register (Fin n × Fin d)), Accessible M D.pull ∧
    ∃ (Y : Hilbert) (J : Split (Dits n) (Register (Fin n × Fin d)) Y)
      (E : Iso (Dits d) Y) (V : Iso (Dits d) x.H),
      (∀ j, E (ket j) = ∑ k, Real.sqrt (wgt k) • J.pair (ket k) (ket (k,j))) ∧
      (∀ j, V (ket j) = x.J (∑ k, Real.sqrt (wgt k) •
        P.divide.pair (a (ket k)) (b (ket (k,j))))) ∧
      ∃ Φ : Channel x.H Y,
        (∀ A B, isometry V (Φ.pull (J.left.pull A * J.right.pull B)) =
          isometry V (P.outer (a.toContinuousLinearMap.comp (A.comp a.toContinuousLinearMap.adjoint)) *
            D.pull B)) ∧ ErrorLE (isometry V ∘ Φ.pull) (isometry E) δ

def jointRegister (w : Field x) (e : Background x) (S : History → Tangent)
    (V : Iso (Dits d) x.H) (R r s ε δ : ℝ) :=
  ∃ n : ℕ, 0 < n ∧ Real.log n ≤ s+ε ∧
  ∃ (p : Fin n → ℝ) (P : Sides x R) (a : Iso (Dits n) P.O)
    (b : Iso (Register (Fin n × Fin d)) P.Z) (U : Iso (Dits d) x.H),
    (∑ k, p k) = 1 ∧ (∀ k, p k ∈ Set.Icc 0 (Real.exp (-s+ε))) ∧
    (∀ j, U (ket j) = x.J (∑ k, Real.sqrt (p k) •
        P.divide.pair (a (ket k)) (b (ket (k,j))))) ∧
    opDistance V U δ ∧ ∃ M, equator w e S r M ∧
      readsBoth (inside x r) P a b p δ ∧ readsBoth M P a b p δ

/-- The cost is the absolute time integral on each reached input,
including every branch. The system and stock both evolve during delivery. -/
def work (P : Apparatus x) (start stop : ℝ) (V : ℝ → Op P.H)
    (U : ℝ → Unitary P.H P.H) (Φ : Pull H P.H) (ρ : State H) (C : ℝ) :=
  let g := fun t => (ρ.read (Φ (pullOp (U t) (deriv V t)))).re
  IntervalIntegrable g volume start stop ∧ (∫ t in start..stop, |g t|) ≤ C

def exchange (V : Iso (Dits d) x.H) (M : Algebra x.H) (δ C : ℝ) :=
  ∃ (P : Apparatus x) (a : Iso (Dits d) P.equipment) (z : Fin d) (k : ℝ)
    (A : ℝ → Op P.H) (U : ℝ → Unitary P.H P.H)
    (full empty : Iso (Dits d) P.H),
    (∀ v, P.A.P {k} (a v) = a v) ∧
    (∀ v, empty v = P.split.pair (V (ket z)) (a v) ∧
      full v = P.split.pair (V v) (a (ket z))) ∧
    ContDiff ℝ 1 A ∧ tsupport A ⊆ Set.Ioo 0 c.length ∧
    (∀ t, A t ∈ P.lab M ∧ ‖A t‖ ≤ C*c.mass) ∧ Evolved P A 0 c.length U ∧
    (∀ ρ : State (Dits d), work P 0 c.length A U (isometry empty) ρ (C*c.mass)) ∧
    ErrorLE (isometry empty ∘ pullOp (U c.length)) (isometry full) δ

structure Reserve (H : Harmonics) where
  δ : ℕ → ℝ
  small : ∀ k : ℕ, δ k ∈ Set.Ioo (0:ℝ) ((2:ℝ)^(-(k:ℝ)^2)) ∧ δ (k+1) < δ k/4
  g : ℕ → ℕ → Wave
  profiles : ∀ k i, (∀ p : ℕ, ContDiff ℝ p (g k i)) ∧
    tsupport (g k i) ⊆ Set.Ioo (δ k/2) (δ k) ∧ (∫ r, ‖g k i r‖^2) = 1 ∧
    ∀ j, i ≠ j → Disjoint (tsupport (g k i)) (tsupport (g k j))

def neighbours (j : ℕ) := Finset.Icc (j-3) (j+3)
def spinTwo {H : Harmonics} (a : Reserve H) (k i : ℕ) (u v : Space3) (s t : Component) :=
  (∑ m, mode H (angularIndex m) (a.g k i) u s * mode H (angularIndex m) (a.g k i) v t) /
    Real.sqrt 5

theorem reserveSeven (j : ℕ) (h : 3 ≤ j) : (neighbours j).card = 7 := by
  simp only [neighbours, Nat.card_Icc]
  omega

end Body
end BH
end QG.ScalarModel
