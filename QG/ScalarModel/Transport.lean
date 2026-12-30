import QG.ScalarModel.BlackHoles.Idle
import QG.ScalarModel.Pilot
import QG.ScalarModel.Scattering

/-! Joint qualifications. End action, passive gauge and section coordinates and normal
histories on the reached input. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius

namespace Transport
variable {c : Constants} {x : Realized c} {H K : Hilbert}
def push (U : Unitary H H) (ρ : State H) (σ : State H) :=
  ∀ B, σ.read B = ρ.read (pullOp U B)

def pulled (U : Unitary H H) (W : Unitary K K) (p : Pull H K) : Pull H K :=
  pullOp U.symm ∘ p ∘ pullOp W

def transportedPrice (U : Unitary H H) (A B : Spectrum H) :=
  Transported A B U ∧
    (∀ v w, Graph A.operator v w ↔ Graph B.operator (U v) (U w)) ∧
    ∀ ρ σ, push U ρ σ → ρ.mean A = σ.mean B

def normalExperiments (U : Unitary H H) :=
  (∀ A, ∃ B, transportedPrice U A B) ∧
  ∀ ρ : State H, ∃ σ, push U ρ σ ∧
    ∀ (K : Hilbert) (W : Unitary K K) (S Y : Type) [MeasurableSpace S] [MeasurableSpace Y]
      [StandardBorelSpace S] [StandardBorelSpace Y] (I : Instrument H K S Y),
    ∃ J : Instrument H K S Y, ∀ s A, MeasurableSet A →
      (∀ B, (J.event s A).pull B = pulled U W (I.event s A).pull B) ∧
      (I.event s A).probability ρ = (J.event s A).probability σ ∧
      ∀ τ, (I.event s A).conditionalState ρ τ →
        ∃ υ, push W τ υ ∧ (J.event s A).conditionalState σ υ

def endMove (x : Realized c) (a : Four) (g : Lorentz) :=
  (x.Q.boosts g).trans (x.C.V a)

def endAction (x : Realized c) :=
  ∀ a g, let U := endMove x a g
         normalExperiments U ∧ U x.o = x.o ∧
         (∀ S, MeasurableSet S → ∀ v,
           U (x.C.charge.P S v) = x.C.charge.P (g.L '' S) (U v)) ∧
         ∀ b (h k : Lorentz), (∀ z, k.L z = g.L (h.L z)) →
           (endMove x b h).trans U = endMove x (a+g.L b) k

/-- Coordinates on the reduced space. A nonlinear change relabels points
and transports tangent tests. It need not give a linear action on labels. -/
def smoothSection (U : Set Label) (f : Label → Label) :=
  IsOpen U ∧ ∀ l : Label →L[ℝ] ℝ, ∀ n (z : Label) (d : Fin n → Label),
    let y := fun p : Fin n → ℝ => z + ∑ i, p i • d i
    ∀ m : ℕ, ContDiffOn ℝ m (fun p => l (f (y p))) (y ⁻¹' U)

def overlap (A : SectionChange) :=
  smoothSection A.source A.chart ∧ smoothSection A.target A.chart.symm ∧
  (∀ z ∈ A.source, ContinuousAt A.chart z ∧ ContinuousAt A.chart.symm (A.chart z)) ∧
    ∀ z ∈ A.source, ∀ u v,
      sigma ((A.tangent z).symm u) ((A.tangent z).symm v) = sigma u v

def second (A B C : SectionChange) :=
  ∀ z ∈ A.source, A.chart z ∈ B.source → z ∈ C.source ∧ C.chart z = B.chart (A.chart z) ∧
    ∀ v, C.tangent z v = B.tangent (A.chart z) (A.tangent z v)

def transportSections (x : Realized c) :=
  let D := x.θ.classical.transitions
  (∀ A, A ∈ D ↔ overlap A) ∧
  (∀ A ∈ D, ∀ z ∈ A.source, ∀ u v,
    sigma (A.tangent z u) (A.tangent z v) = sigma u v ∧
    ∀ F : Label → Label → Op x.H, ∃ G : Label → Label → Op x.H,
      ∀ y ∈ A.source, ∀ w, G (A.chart y) (A.tangent y w) = F y w) ∧
  ∀ A ∈ D, ∀ B ∈ D, ∀ C ∈ D, second A B C →
    ∀ z ∈ A.source, A.chart z ∈ B.source → ∀ v,
      (C.tangent z).symm v = (A.tangent z).symm ((B.tangent (A.chart z)).symm v)

def zeroEnd (u : Four ≃ Four) (P Q : Four) :=
  (∀ n : ℕ, ContDiff ℝ n u ∧ ContDiff ℝ n u.symm) ∧ P-Q = 0 ∧
    ∀ t, Tendsto (fun y => u (t,y)-(t,y)) (cocompact Space3) (𝓝 0) ∧
      ∀ v, Tendsto (fun y => fderiv ℝ u (t,y) v) (cocompact Space3) (𝓝 v)

def changeGauge (x : Realized c) :=
  ∀ u P Q, zeroEnd u P Q → ∀ g φ, (∀ n : ℕ, ContDiff ℝ n g ∧ ContDiff ℝ n φ) →
    (∀ p, fieldEq c g φ p = 0 ∧ (g p).det < 0 ∧ (g p).transpose = g p) →
    let G := fun p => Matrix.of fun i j => metricPair (g (u p))
      (fderiv ℝ u p (unit4 i)) (fderiv ℝ u p (unit4 j))
    (∀ p, fieldEq c G (φ ∘ u) p = 0) ∧
    ∀ F : Four → Op x.H, ∃ T : Four → Op x.H, (∀ p, T p = F (u p)) ∧
      ∀ ρ : State x.H, ∀ p, ρ.read (T (u.symm p)) = ρ.read (F p)

def followEvents : List (Operation H H) → Op H → Op H
  | [], A => A
  | M :: s, A => M.pull (followEvents s A)

def reached (H : Hilbert) :=
  ∀ ρ : State H, ∀ M : Operation H H,
    ((M.probability ρ = 0 ∧ ∀ t A, ρ.read (followEvents (M::t) A) = 0) ∨
     ∃ σ, M.conditionalState ρ σ ∧ ∀ t A, ρ.read (followEvents (M::t) A) =
       M.probability ρ • σ.read (followEvents t A))

def independent (H : Hilbert) :=
  ∀ (K : Hilbert) (ρ : State H) (σ : State K), ∃ (L : Hilbert) (T : Split H K L)
    (r : State L), productState T ρ σ r ∧
      ∀ A : Operation H H, ∀ B : Operation K K,
        (r.read (T.left.pull (A.pull 1) * T.right.pull (B.pull 1))).re =
          A.probability ρ * B.probability σ

def compatible (x : Realized c) :=
  globals x ∧ Consistent x.H ∧ reached x.H ∧ independent x.H ∧
    endAction x ∧ transportSections x ∧ changeGauge x

theorem selected (M : Operation H K) (ρ : State H) (σ : State K)
    (h : M.conditionalState ρ σ) (n : Operation K K) :
    ρ.read (M.pull (n.pull 1)) = M.probability ρ • σ.read (n.pull 1) := h.2 _

end Transport

end QG.ScalarModel
