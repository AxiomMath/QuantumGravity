import QG.ScalarModel.Radiation

/-! Exposition, `def:tree`. Square-free coefficients by mixed partials at zero on signed
plane waves. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius

def Constants.vertex (c : Constants) := Real.sqrt (32 * Real.pi * c.G / c.hbar)
def invariantMass (p : Four) := Real.sqrt (-minkowski p p)
abbrev CTensor := Matrix Index Index ℂ
abbrev Mode := CTensor × ℂ
abbrev PlaneField := Four → Mode
abbrev PairIndex (r s : ℕ) := Fin r ⊕ Fin s

def eta : CTensor := Matrix.diagonal fun i => if i = 0 then -1 else 1

def complexD (f : Four → ℂ) (i : Index) (X : Four) := fderiv ℝ f X (unit4 i)

def christoffel (g : Four → CTensor) (x : Four) (a i j : Index) : ℂ :=
  (∑ b, (g x)⁻¹ a b * (complexD (fun p => g p b j) i x +
    complexD (fun p => g p b i) j x - complexD (fun p => g p i j) b x)) / 2

def ric (g : Four → CTensor) (x : Four) : CTensor :=
  Matrix.of fun i j => ∑ a,
    (complexD (fun z => christoffel g z a j i) a x -
      complexD (fun z => christoffel g z a a i) j x +
      ∑ b, (christoffel g x a a b * christoffel g x b j i -
            christoffel g x a j b * christoffel g x b a i))

def traceWith (g T : CTensor) := ∑ i, ∑ j, g i j * T i j
def tensorMetric (c : Constants) (v : PlaneField) (X : Four) : CTensor := eta + c.vertex • (v X).1
def gradProduct (v : PlaneField) (X : Four) : CTensor :=
  Matrix.of fun i j => complexD (fun p => (v p).2) i X * complexD (fun p => (v p).2) j X

def lagrangian (c : Constants) (v : PlaneField) : ℂ :=
  let g := tensorMetric c v
  (-(g 0).det) ^ (1/2 : ℂ) *
    traceWith (g 0)⁻¹ ((2 / (c.vertex : ℂ) ^ 2) • ric g 0 - (1/2 : ℂ) • gradProduct v 0)

/-- Euler gradients with lower indices on the input wave and both
free indices raised on the metric gradient. -/
def euler (c : Constants) (v : PlaneField) : Mode :=
  let g := tensorMetric c v
  let h := (g 0)⁻¹
  let R := ric g 0
  let T := gradProduct v 0
  let J := (-2 / (c.vertex : ℂ) ^ 2) • (R - (traceWith h R / 2) • g 0) +
    (1/2 : ℂ) • (T - (traceWith h T / 2) • g 0)
  let φ := fun x => (v x).2
  let s := ∑ i, ∑ j, h i j * (complexD (complexD φ j) i 0 -
    ∑ a, christoffel g 0 a i j * complexD φ a 0)
  (-(g 0).det) ^ (1/2 : ℂ) • (c.vertex • (h * J * h), s)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Using each variable once removes powers eᵢ² without factorials. -/
def coefficient {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : Finset ι) (f : (ι → ℝ) → V) :=
  A.toList.foldr (fun i g t => fderiv ℝ g t (Pi.single i 1)) f 0

def squareMass (k : ι → Four) (A : Finset ι) : ℝ :=
  minkowski (∑ i ∈ A, k i) (∑ i ∈ A, k i)

def insertWave (k : ι → Four) (A : Finset ι) (u : Mode) (t : ι → ℝ) (X : Four) : Mode :=
  (∏ i ∈ A, t i) • cis (minkowski (∑ i ∈ A, k i) X) • u

def deDonder (p : ℝ) (v : Mode) : Mode :=
  p⁻¹ • (eta * v.1 * eta - (traceWith eta v.1 / 2) • eta, v.2)

def partialTree (c : Constants) (k : ι → Four) (u : ι → Mode) :
    ℕ → (ι → ℝ) → PlaneField
  | 0 => fun t X => ∑ i, insertWave k {i} (u i) t X
  | j+1 => fun t X =>
    let v := partialTree c k u j
    v t X + ∑ A ∈ Finset.univ.powersetCard (j+2),
      insertWave k A (deDonder (squareMass k A) (coefficient A (euler c ∘ v))) t X

def tree (c : Constants) (k : ι → Four) (u : ι → Mode) : ℂ :=
  coefficient Finset.univ (lagrangian c ∘ partialTree c k u (Fintype.card ι - 3))

def spatialPolarization (T : Mat3) : Mode :=
  (Matrix.of (Fin.cases 0 (fun i => Fin.cases 0 (fun j => ↑(T i j)))), 0)

def scalarMode : Mode := (0,1)

def basisMode (k : Space3) : Component → Mode
  | .inr _ => scalarMode
  | .inl (i,j) => spatialPolarization (TTproject k (Matrix.of fun a b =>
      (kr i a * kr j b + kr i b * kr j a) / 2))

variable {r s : ℕ}

def signedLegs (p : Shell r) (q : Shell s) : PairIndex r s → Four :=
  Sum.elim (nullVec ∘ p) (fun j => -nullVec (q j))

def treeEntry (c : Constants) (p : Shell r) (q : Shell s) (i : Spins r) (j : Spins s) : ℂ :=
  tree c (signedLegs p q)
    (Sum.elim (fun a => basisMode (p a) (i a)) (fun b => basisMode (q b) (j b)))

def internal (ι : Type) [Fintype ι] : Finset (Finset ι) :=
  Finset.univ.powerset.filter fun A => 2 ≤ A.card ∧ A.card + 2 ≤ Fintype.card ι

def Hard (P : Set (Shell r)) (Q : Set (Shell s)) : Prop :=
  IsCompact P ∧ IsCompact Q ∧ ∃ δ : ℝ, 0 < δ ∧
    (∀ p ∈ P, (∀ i, δ ≤ ‖p i‖) ∧ δ ≤ invariantMass (∑ i, nullVec (p i))) ∧
    (∀ q ∈ Q, (∀ i, δ ≤ ‖q i‖) ∧ δ ≤ invariantMass (∑ i, nullVec (q i))) ∧
    ∀ p ∈ P, ∀ q ∈ Q, (∑ a, signedLegs p q a) = 0 →
      ∀ A ∈ internal (PairIndex r s), δ ≤ |squareMass (signedLegs p q) A|

def plusMode (a b : Space3) :=
  spatialPolarization (Matrix.of fun i j => (a i * a j - b i * b j) / Real.sqrt 2)

def fiveShape (d η : ℝ) : PairIndex 2 3 → Four :=
  signedLegs ![d • axis 2, (-d) • axis 2]
    ![(d*η) • axis 1, d • (Real.sqrt (1-η) • axis 0 - (η/2) • axis 1),
      d • ((-Real.sqrt (1-η)) • axis 0 - (η/2) • axis 1)]

def fiveScreen (η : ℝ) : PairIndex 2 3 → Mode :=
  let a := 1-η
  let b := fun t : ℝ => (1+a)⁻¹ • ((1-a) • axis 0 + t • axis 1)
  Sum.elim (fun _ => scalarMode)
    ![plusMode (axis 2) (axis 0), plusMode (axis 2) (b (2*Real.sqrt a)),
      plusMode (axis 2) (b (-2*Real.sqrt a))]

def fiveCoefficient (c : Constants) (d η : ℝ) :=
  let a := 1-η
  c.vertex ^ 3 * d ^ 2 / (2 * Real.sqrt 2) *
    ((9 * (1-a) ^ 4 + 8*a*(1+a^2)) / (4*(1-a)*(1+a)^2))

def Recoil (c : Constants) : Prop :=
  ∀ d > (0 : ℝ), ∀ η ∈ Set.Ioo (0 : ℝ) 1,
    tree c (fiveShape d η) (fiveScreen η) = fiveCoefficient c d η

end QG.ScalarModel
