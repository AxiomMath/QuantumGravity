import QG.ScalarModel.Amplitudes

/-! Operational notation for normal maps, stocks, full flags and estimates across the
volumes. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

abbrev Register (ι : Type) [Fintype ι] : Hilbert := .mk (EuclideanSpace ℂ ι)
abbrev Dits (n : ℕ) := Register (Fin n)
abbrev Qubit := Dits 2
abbrev State (H : Hilbert) := Density H.E
abbrev Pull (H K : Hilbert) := Op K → Op H
abbrev Algebra (H : Hilbert) := Set (Op H)

variable {c : Constants} {x : Realized c} {H K L : Hilbert} {ι : Type} [Fintype ι]

def ket (i : ι) : (Register ι).E := EuclideanSpace.basisFun ι ℂ i
def outer (u : H.E) (v : K.E) : Between K H := InnerProductSpace.rankOne ℂ u v
def mu (i j : ι) : Op (Register ι) := outer (ket i) (ket j)
def diag (i : ι) := mu i i
def projector (J : Iso H K) := J.toContinuousLinearMap.comp J.toContinuousLinearMap.adjoint

def stateAt (i : ι) : State (Register ι) :=
  Density.pure (ket i) ((EuclideanSpace.basisFun ι ℂ).norm_eq_one i)

def commutant (M : Algebra H) : Algebra H := {T | ∀ A ∈ M, Commute T A}
def generated (M : Algebra H) : Algebra H :=
  commutant (commutant (M ∪ (fun A => A.adjoint) '' M))

def Accessible (M : Algebra H) (Φ : Pull H K) : Prop := ∀ A, Φ A ∈ M
def IsChannel (Φ : Pull H K) : Prop := ∃ T : Channel H K, ∀ B, Φ B = T.pull B
def Reduced (Φ : Pull H K) (ρ : State H) (σ : State K) : Prop :=
  ∀ B, σ.read B = ρ.read (Φ B)
def RepresentsChannel (Φ : Pull H K) (g : State H → State K) : Prop :=
  IsChannel Φ ∧ ∀ ρ, Reduced Φ ρ (g ρ)

def identityOp (H : Hilbert) : Pull H H := id
def oneKraus (V : Between H K) : Pull H K := fun B => V.adjoint.comp (B.comp V)
def isometry (V : Iso H K) := oneKraus V.toContinuousLinearMap
def constantMap (H : Hilbert) (σ : State K) : Pull H K := fun B => σ.read B • (1 : Op H)
def waitMap (x : Realized c) (t : ℝ) : Pull x.H x.H := pullOp (x.wait t)

def ErrorLE (Φ Ψ : Pull H K) (δ : ℝ) (P : Set (State H) := Set.univ) : Prop :=
  ∃ V W : Channel H K, (∀ B, Φ B = V.pull B ∧ Ψ B = W.pull B) ∧ completeError V W P ≤ δ

def PrivateLE (Φ : Pull H K) (δ : ℝ) (P : Set (State H) := Set.univ) : Prop :=
  ∃ V : Channel H K, (∀ B, Φ B = V.pull B) ∧ replacementDistance V P ≤ δ

def CanDecode (Φ : Pull H K) (δ : ℝ) (P : Set (State H) := Set.univ) : Prop :=
  IsChannel Φ ∧ ∃ D : Channel K H, ErrorLE (Φ ∘ D.pull) (identityOp H) δ P

def Distinguishes (Φ : Pull H K) (ρ σ : State H) (d : ℝ) : Prop :=
  ∃ B : Op K, 0 ≤ B ∧ B ≤ 1 ∧ d ≤ |(ρ.read (Φ B) - σ.read (Φ B)).re|

def TV {Y : Type} [MeasurableSpace Y] (ν μ : Measure Y) : ℝ :=
  sSup {a | ∃ D, MeasurableSet D ∧ a = |ν.real D - μ.real D|}

def Prints {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    {S : Type} [MeasurableSpace S] [StandardBorelSpace S] (I : Instrument H K S Y)
    (s : S) (ρ : State H) (ν : Measure Y) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ D, MeasurableSet D → ν.real D = (I.event s D).probability ρ

def Installed (x : Realized c) (r : Request x.H) : Prop :=
  x.Q.operation r = some r.proposed

def globals (x : Realized c) : Prop := ∀ r : Request x.H, Installed x r

theorem alwaysInstalled (h : ∀ r, x.θ.available r = true) : globals x := by
  intro r
  unfold Installed
  simp [x.Q.implements, h]

/-- Both legs are actual normal, unital matrix algebras on the same carrier. -/
structure Split (H K L : Hilbert) where
  pair : H.E → K.E → L.E
  inner : ∀ a b c d, ⟪pair a b, pair c d⟫_ℂ = ⟪a,c⟫_ℂ * ⟪b,d⟫_ℂ
  full : Dense (Submodule.span ℂ {v | ∃ a b, v = pair a b} : Set L.E)
  left : Channel L H
  right : Channel L K
  first : ∀ A a b, left.pull A (pair a b) = pair (A a) b
  second : ∀ A a b, right.pull A (pair a b) = pair a (A b)

def productState (J : Split H K L) (ρ : State H) (σ : State K) (τ : State L) : Prop :=
  ∀ A B, τ.read (J.left.pull A * J.right.pull B) = ρ.read A * σ.read B

def Fresh (J : Split H K L) (σ : State K) (Φ : Pull H L) : Prop :=
  IsChannel Φ ∧ ∀ A B, Φ (J.left.pull A * J.right.pull B) = σ.read B • A

def ProductAction {A B E : Hilbert} (J : Split H K L) (J' : Split A B E)
    (Φ : Pull H A) (Ψ : Pull K B) (Λ : Pull L E) : Prop :=
  IsChannel Φ ∧ IsChannel Ψ ∧ IsChannel Λ ∧
    ∀ P Q, Λ (J'.left.pull P * J'.right.pull Q) = J.left.pull (Φ P) * J.right.pull (Ψ Q)

def stateMean (ρ : State H) (A : Spectrum H) : ℝ := (ρ.mean A).toReal

def VectorInput (Φ : Pull H K) (v : H.E) (σ : State K) : Prop :=
  ‖v‖ = 1 ∧ ∀ B, σ.read B = ev v (Φ B)

def MeanBound (ρ : State H) (A : Spectrum H) (b : ℝ) : Prop :=
  ρ.mean A ≤ ENNReal.ofReal b ∧ 0 ≤ b

def scatterLaw (x : Realized c) (ρ : State x.H) (f : Four → ℝ) : ℝ≥0∞ :=
  ∑' i, ∫⁻ p, ENNReal.ofReal (f p) ∂x.C.charge.law (ρ.vec i)

def chargeError (x : Realized c) (ρ : State x.H) (p : Four) (δ : ℝ) : Prop :=
  scatterLaw x ρ (fun q => ‖q-p‖^2) ≤ ENNReal.ofReal (δ^2)

def probability (ρ : State H) (P : Op H) := (ρ.read P).re

def appliesRms (ρ : State H) (A : PartialOp H) (a δ : ℝ) : Prop :=
  ∃ v : ℕ → H.E, (∀ i, Graph A (ρ.vec i) (v i)) ∧
    ∑' i, ENNReal.ofReal (‖v i - a • ρ.vec i‖^2) ≤ ENNReal.ofReal (δ^2)

def big {α : Type} (l : Filter α) (f g : α → ℝ) :=
  ∃ B > (0 : ℝ), ∀ᶠ n in l, |f n| ≤ B * |g n|

def little {α : Type} (l : Filter α) (f g : α → ℝ) :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in l, |f n| ≤ ε * |g n|

def comparable {α : Type} (l : Filter α) (f g : α → ℝ) := big l f g ∧ big l g f

def subpower {α : Type} (l : Filter α) (s f : α → ℝ) (p : ℝ) :=
  ∀ ε > (0 : ℝ), ∀ᶠ i in l, |f i| ≤ s i ^ (p + ε)

def rapid {α : Type} (l : Filter α) (s f : α → ℝ) :=
  ∀ p > (0 : ℝ), big l f fun i => s i ^ (-p)

def log2 (x : ℝ) := Real.log x / Real.log 2

end QG.ScalarModel
