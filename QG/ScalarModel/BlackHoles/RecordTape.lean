import QG.ScalarModel.BlackHoles.Storage

/-! Volumes IV and V · Finite radiation memories. Every prefix is a marginal of one reached
state. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
namespace RecordTape

structure Tape where
  n : ℕ
  digits : Fin n → ℕ
  positive : ∀ i, 0 < digits i
  time : Fin n → ℝ
  ordered : Monotone time

variable (P : Tape)
abbrev Tape.String := ∀ j, Fin (P.digits j)
abbrev Tape.H := Register P.String
abbrev Tape.Part := Finset (Fin P.n)

def Tape.through (u : ℝ) := Finset.univ.filter (fun i => P.time i ≤ u)
def Tape.during (I : Set ℝ) := Finset.univ.filter (fun i => P.time i ∈ I)
def identical (A : P.Part) (x y : P.String) := ∀ i ∈ A, x i = y i

def blockUnit (A : P.Part) (x y : P.String) : Op P.H :=
  ∑ u, ∑ v, if identical P A u x ∧ identical P A v y ∧ identical P Aᶜ u v then mu u v else 0

def Tape.algebra (A : P.Part) : Algebra P.H :=
  generated {B | ∃ x y, B = blockUnit P A x y}

structure Marginals (P : Tape) where
  H : P.Part → Hilbert
  K : P.Part → Hilbert
  split : ∀ A, Split (H A) (K A) P.H
  left : ∀ A, Set.range (split A).left.pull = P.algebra A
  right : ∀ A, Set.range (split A).right.pull = P.algebra Aᶜ

variable {P} (d : Marginals P)
def Marginals.read (A : P.Part) := (d.split A).left.pull
def Marginals.past (u : ℝ) := d.read (P.through u)
def Marginals.size (ρ : State P.H) (A : P.Part) (s : ℝ) :=
  ∃ σ, Reduced (d.read A) ρ σ ∧ EntropyRead σ s

theorem nested (P : Tape) {s t : ℝ} (h : s ≤ t) : P.through s ⊆ P.through t := by
  intro i hi
  simp only [Tape.through, Finset.mem_filter, Finset.mem_univ, true_and] at *
  exact hi.trans h

structure Ranges (n : ℕ) (T : ℝ) where
  left : Fin n → ℝ
  right : Fin n → ℝ
  ordered : ∀ i, 0 ≤ left i ∧ left i ≤ right i ∧ right i ≤ T
  disjoint : Pairwise fun i j => Disjoint (Set.Ioc (left i) (right i)) (Set.Ioc (left j) (right j))

variable {n : ℕ} {T : ℝ}
def Ranges.set (I : Ranges n T) := ⋃ i, Set.Ioc (I.left i) (I.right i)
def Ranges.increment (I : Ranges n T) (s : ℝ → ℝ) :=
  ∑ i, (s (I.right i) - s (I.left i))

variable {A B H : Hilbert}
def distill (J : Split A B H) (ρ : State H) (s δ bits : ℝ) :=
  ∃ n k : ℕ, 0 < n ∧ 0 < k ∧ |Real.log n-s| ≤ bits ∧ Real.log k ≤ bits ∧
    ∃ (Y : Hilbert) (T : Split (Dits n) (Dits n) Y)
      (code : Fin k → Operation A (Dits n)) (reply : Fin k → Channel B (Dits n))
      (Φ : Channel H Y) (τ r : State Y),
      (∑ j, (code j).pull 1) = 1 ∧
      (∀ X Z, Φ.pull (T.left.pull X * T.right.pull Z) =
        ∑ j, J.left.pull ((code j).pull X) * J.right.pull ((reply j).pull Z)) ∧
      Reduced Φ.pull ρ τ ∧ BellState T r ∧ predual τ r ≤ δ

def jointSizes (J : Split P.H B H) (ρ : State H) (S : P.Part) (x y z m : ℝ) :=
  ∃ (K : Hilbert) (Q : Split (d.H S) B K) (Φ : Channel H K) (r : State K),
    (∀ X Z, Φ.pull (Q.left.pull X * Q.right.pull Z) =
      J.left.pull (d.read S X) * J.right.pull Z) ∧
    Reduced Φ.pull ρ r ∧ EntropyRead r z ∧ InformationRead Q r m ∧
    ∃ a b, Reduced Q.left.pull r a ∧ Reduced Q.right.pull r b ∧
      EntropyRead a x ∧ EntropyRead b y

def correlated (J : Split P.H B H) (ρ : State H) (S : P.Part) (x y δ : ℝ) :=
  ∃ s t u v, jointSizes d J ρ S s t u v ∧
    |s-x| + |t-y| + |u-(y-x)| + |v-2*x| ≤ δ

def prefixSizes (J : Split P.H B H) (ρ : State H) (s : ℝ → ℝ) (T R δ : ℝ) (n : ℕ) :=
  (∀ y ∈ Set.Icc (0:ℝ) T, correlated d J ρ (P.through y) (s y*R^2) (s T*R^2) (δ*R^2)) ∧
  ∀ I : Ranges n T, correlated d J ρ (P.during I.set) (I.increment s*R^2) (s T*R^2) (δ*R^2)

def reads (Φ : Pull A P.H) (ρ : State A) (t s δ : ℝ) :=
  ∃ r u, Reduced Φ ρ r ∧ d.size r (P.through t) u ∧ |u-s| ≤ δ

end RecordTape
end QG.ScalarModel
