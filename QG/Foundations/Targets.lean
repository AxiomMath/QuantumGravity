import QG.Foundations.Removal
import QG.Foundations.ScalarGram
import Mathlib

/- These definitions fix the types, conventions and quantifier order
   for registration, kernel domination, spectral tests and column limits. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexOrder

namespace QG.Targets

section Registration

variable (F H : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def ExactRegistration : Prop :=
  CompleteSpace F → TopologicalSpace.SeparableSpace F →
  CompleteSpace H → TopologicalSpace.SeparableSpace H →
  ¬FiniteDimensional ℂ F → ¬FiniteDimensional ℂ H →
  ∀ (n : ℕ) (v : Fin n → F) (w : Fin n → H), Matrix.gram ℂ v = Matrix.gram ℂ w →
    ∃ J : F ≃ₗᵢ[ℂ] H, ∀ i, J (v i) = w i

variable {ι : Type*} (E : ι → Type*) [∀ a, NormedAddCommGroup (E a)]
    [∀ a, InnerProductSpace ℂ (E a)]

/-- No dependence or rank hypothesis on the columns. -/
def FiniteRegistration (l : Filter ι) : Prop :=
  (∀ a, CompleteSpace (E a)) → (∀ a, TopologicalSpace.SeparableSpace (E a)) →
  CompleteSpace H → TopologicalSpace.SeparableSpace H →
  l.NeBot → (∀ a, ¬FiniteDimensional ℂ (E a)) → ¬FiniteDimensional ℂ H →
  ∀ (n : ℕ) (v : ∀ a, Fin n → E a) (w : Fin n → H),
    (∀ i j, Tendsto (fun a => ⟪v a i, v a j⟫_ℂ) l (𝓝 ⟪w i, w j⟫_ℂ)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l, ∃ J : E a ≃ₗᵢ[ℂ] H, ∀ i, ‖J (v a i) - w i‖ < ε

end Registration

/-- K2. A dominated kernel is represented by a positive contraction.
    Apply independently to any set of kernel-preserving displacement prefixes. -/
def Domination {X : Type*} (K : Kernel X) : Prop :=
  ∀ L : Matrix X X ℂ, L.PosSemidef → (K.matrix - L).PosSemidef →
    ∃ T : K.Space →L[ℂ] K.Space, T.IsPositive ∧ ‖T‖ ≤ 1 ∧
      (∀ i j, L i j = ⟪K.vector i, T (K.vector j)⟫_ℂ) ∧
      ∀ (p : X → X) (h : ∀ i j, K.matrix (p i) (p j) = K.matrix i j),
        Function.Surjective (K.lift p h) →
        ((∀ i j, L (p i) (p j) = L i j) ↔ ∀ v, T (K.lift p h v) = K.lift p h (T v))

/-- K3. For one displaced diagonal measure family. The filter includes
    all strengths. An infinite tail cannot evaluate to zero by totalization. -/
def FirstMomentTail {ι : Type*} (l : Filter ι) (μ : ι → Measure ℝ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧
    ∀ᶠ a in l, (∫⁻ e in Set.Ioi M, ENNReal.ofReal e ∂μ a) < ε

section Partial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The Stone problem for W(tz), with the maximal derivative domain.
    For a wait use U(-ℏ t) in this signature. -/
def Generator [CompleteSpace H] (U : ℝ → (H ≃ₗᵢ[ℂ] H)) : Prop :=
  (∀ s t v, U s (U t v) = U (s + t) v) → (∀ v, Continuous fun t => U t v) →
  ∃ A : H →ₗ.[ℂ] H, IsSelfAdjoint A ∧
    ∀ v y : H, HasDerivAt (fun t => U t v) (Complex.I • y) 0 ↔
      ∃ hv : v ∈ A.domain, A ⟨v, hv⟩ = y

/-- Before subtraction. This asserts simplicity, including existence.
    The lower bound and eigenvalue refer to the same self-adjoint operator. -/
def SimpleBottom [CompleteSpace H] (A : H →ₗ.[ℂ] H) (e : ℝ) (g : H) : Prop :=
  IsSelfAdjoint A ∧ ‖g‖ = 1 ∧
  (∃ hg : g ∈ A.domain, A ⟨g, hg⟩ = e • g) ∧
  (∀ v : A.domain, e * ‖(v : H)‖ ^ 2 ≤ (⟪(v : H), A v⟫_ℂ).re) ∧
  ∀ v : A.domain, A v = e • (v : H) → ∃ c : ℂ, (v : H) = c • g

/-- Each letter is already interpreted as its actual operator graph.
    A bounded letter has domain ⊤. -/
def Evaluates : List (H →ₗ.[ℂ] H) → H → H → Prop
  | [], g, v => g = v
  | A :: rest, g, v => ∃ u : A.domain, Evaluates rest g u ∧ A u = v

end Partial

section Columns

variable {bg bs : ℕ} {J : ℕ → ℕ → ℕ} {P H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {E : ℕ → ℕ → Type*} [∀ g s, NormedAddCommGroup (E g s)]
    [∀ g s, InnerProductSpace ℂ (E g s)]

/-- One fixed pattern and one compact parameter set. In the existence
    theorem quantify the identification *before* choosing either.
    This type excludes a dependence of the map on degree or wall. -/
def Column (embed : ∀ g s : ℕ, 0 < g → 0 < s → (ℕ → ℝ) → (ℕ → ℝ) → (E g s ≃ₗᵢ[ℂ] H))
    (ground : ∀ a : Setting bg bs J, E a.g a.s) (vac : H)
    (letters : ∀ a : Setting bg bs J, P → List (E a.g a.s →ₗ.[ℂ] E a.g a.s))
    (limit : P → List (H →ₗ.[ℂ] H)) (C : Set P) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ a in Setting.removal bg bs J, ∀ p ∈ C,
    ∃ v w, Evaluates (letters a p) (ground a) v ∧ Evaluates (limit p) vac w ∧
      ‖embed a.g a.s a.g_pos a.s_pos (fun n => a.shapeG n) (fun n => a.shapeS n) v - w‖ < ε

end Columns
end QG.Targets
