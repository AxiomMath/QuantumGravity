import QG.ScalarModel.LabClock
import QG.ScalarModel.LabFrame

/-! Volume III · Physical clock band. A finite number of generators over the total-momentum
multiplier algebra suffices at each dyad. Test the full generator image and either sign of
the wait in the final coordinates. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace Lab
variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}

variable {j : ℕ}

def finiteFibres (x : Realized c) (P : Op x.H) :=
  ∃ m, ∃ v : Fin m → x.H.E,
    let columns := {u | ∃ k, ∃ f : Space3 → ℂ, IsBoundedBorel f ∧
      u = x.F.charge.bounded (fun p => f p.2) (v k)}
    ∀ z, P z ∈ closure (Submodule.span ℂ columns : Set x.H.E)

def projection (D : Labels x j) (P : Op x.H) :=
  IsSelfAdjoint P ∧ P*P = P ∧ D.U * P = P ∧ finiteFibres x P ∧
    (∀ a, Commute P (shiftOrigin x 1 a)) ∧
    (∀ R : Lorentz, R.L (1,0) = (1,0) → Commute P (unitaryOp (x.F.boost R))) ∧
    Commute P (unitaryOp x.θ.boundary.symmetry.sign) ∧
    ∀ v, P (x.θ.boundary.symmetry.mate v) = x.θ.boundary.symmetry.mate (P v)

def compressed {H : Hilbert} (j : ℕ) (P A : Op H) :=
  baseMass j • (1 : Op H) + (physicalS j)⁻¹ • (P*A*P)

def clockFit (x : Realized c) (j : ℕ) (P A : Op x.H) :=
  let K := compressed j P A
  let b := Real.exp (-physicalS j)
  ∀ v, (∃ y, Graph x.D.energy.operator (x.J (P v)) y ∧
    ‖x.J.symm y - c.mass • K (P v)‖ ≤ c.mass*b*‖P v‖) ∧
    ∀ t : ℝ, ‖x.J.symm (x.wait (c.length*t) (x.J (P v))) -
      NormedSpace.exp ((-Complex.I * t) • K) (P v)‖ ≤ |t| * b*‖P v‖

structure StockBand (A : OscFrame w ι) (j : ℕ) (ε : ℝ) where
  labels : Labels x j
  B : Triangle
  E : Envelopes
  narrow : E.ξ ≤ ε
  D : Ordinary A
  r : ℕ
  modes : DialBank x r
  orthogonal : clockPlane modes A
  d : Op x.H
  symmetry : conjugateRows modes d
  kernel : Op x.H
  shifted : internalAction labels B d kernel
  bounded : IsSelfAdjoint kernel ∧ ‖kernel‖ ≤ physicalS j
  P : Op x.H
  support : projection labels P
  fit : clockFit x j P kernel

variable {A : OscFrame w ι} {ε : ℝ} (U : StockBand A j ε)

def lowWait (X : Forty) (a : ℝ) : Op x.H :=
  let V := moved x U.B (physicalS j) X
  NormedSpace.exp ((-Complex.I * (a / physicalS j * U.B.ζ (gram X) : ℝ)) •
    (V * U.d * V.adjoint))

def priceSq (x : Realized c) (m : ℕ) (v : x.H.E) :=
  ∑' n, ∫⁻ k : Shell n,
    ENNReal.ofReal ((1+(n:ℝ)+(freeTotal c.hbar k).1 / c.mass)^(2*m) *
      ∑ a, ‖x.F.wave n v k a‖^2)

def highColumn (D : Labels x j) (u : Forty → x.H.E) (v : x.H.E) :=
  MemLp u 2 volume ∧ ∀ z, ⟪z,v⟫_ℂ = ∫ X, ⟪D.atFrame z X,u X⟫_ℂ

/-- Projection is after propagation. The common fast phase includes
the initial interval from -S and any backwards flights. -/
def costThrough (q : ℕ) (a : ℝ) (v : ℕ → x.H.E) (u : ℕ → Forty → x.H.E) :=
  ∃ b : ℕ → x.H.E, (∀ h, highColumn U.labels (u h) (b h)) ∧
    (∀ h, ‖U.P (b h)-b h‖ ≤ (physicalS j)^(-2:ℤ)) ∧
    ∀ m ≤ q, (∑' h, priceSq x m
      (x.J.symm (v h) - cis (-baseMass j*(a+physicalS j)) • U.P (b h))) ≤
        ENNReal.ofReal ((j:ℝ)^(-2*(q:ℤ)))

theorem onBand (v : x.H.E) :
    U.labels.U (U.P v) = U.P v ∧
    ∃ y, Graph x.D.energy.operator (x.J (U.P v)) y := by
  refine ⟨?_, (U.fit v).1.imp (fun _ h => h.1)⟩
  exact DFunLike.congr_fun U.support.2.2.1 v

theorem reverseWait (v : x.H.E) (t : ℝ) :
    ‖x.J.symm (x.wait (c.length*(-t)) (x.J (U.P v))) -
      NormedSpace.exp ((-Complex.I * (-t:ℝ)) • compressed j U.P U.kernel) (U.P v)‖ ≤
        |t| * Real.exp (-physicalS j)*‖U.P v‖ := by
  simpa only [abs_neg] using (U.fit v).2 (-t)

end Lab

end QG.ScalarModel
