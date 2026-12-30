import QG.ScalarModel.Information
import QG.ScalarModel.Realization

/-! Joint recovery on the full commutant, all retained records, and driven field/equipment
histories. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
variable {c : Constants} {x : Realized c} {H K L : Hilbert} {ι : Type} [Fintype ι]

def BellError (Φ : Pull H H) (ε : ℝ) : Prop :=
  IsChannel Φ ∧ ∀ (R : Type) [Countable R] (v : Idle H R) (hv : ‖v‖ = 1),
    ∃ T : Channel H H, (∀ B, Φ B = T.pull B) ∧
      ∃ σ, Applies T (Density.pure v hv) σ ∧
        1 - (σ.read (InnerProductSpace.rankOne ℂ v v)).re ≤ ε

def IdleMutual (Φ : Pull H K) (δ : ℝ) :=
  ∀ (R A B : Hilbert) (J : Split H R A) (J' : Split K R B)
    (ρ : State A), ∃ (Λ : Pull A B) (σ : State B) (r : State R) (k : State K) (τ : State B),
      ProductAction J J' Φ (identityOp R) Λ ∧ Reduced Λ ρ σ ∧
      Reduced J'.right.pull σ r ∧ Reduced J'.left.pull σ k ∧
      productState J' k r τ ∧ relative σ τ ≤ ENNReal.ofReal δ

/-- The normal relative entropy on an algebra is tested via arbitrary finite
receiving channels. Finite matrix subalgebras are included. -/
def Leakage (Φ : Pull H K) (M : Algebra K) (δ : ℝ) :=
  ∀ n (E : Channel K (Dits n)), Accessible M E.pull → IdleMutual (Φ ∘ E.pull) δ

def PrivateAccess (Φ : Pull H K) (M : Algebra K) (δ : ℝ) :=
  RestrictedPrivacy Φ M δ ∧ Leakage Φ M δ

def JointDecoder (Φ : Pull H K) (M : Algebra K) (D : Channel K H) (δ : ℝ) :=
  IsChannel Φ ∧ Accessible M D.pull ∧ BellError (Φ ∘ D.pull) δ ∧
    PrivateAccess Φ (commutant M) δ ∧
    ∃ ν : State K, ∀ (A B : Hilbert) (E : Channel K A), Accessible (commutant M) E.pull →
      ∀ J : Split H A B, ∃ (V W : Pull H B),
        (∀ P Q, V (J.left.pull P * J.right.pull Q) = Φ (D.pull P * E.pull Q) ∧
          W (J.left.pull P * J.right.pull Q) = ν.read (E.pull Q) • P) ∧ ErrorLE V W δ

def ThreeRecovery (Φ : Pull H K) (M : Algebra K) (δ : ℝ) :=
  ∃ D, JointDecoder Φ M D δ

def ObservableFailure (Φ : Pull H K) (M : Algebra K) (P : Op K) (δ : ℝ) :=
  P ∈ M ∧ IsSelfAdjoint P ∧ P * P = P ∧ ∀ ρ : State H, (ρ.read (Φ P)).re ≤ δ

structure Apparatus (x : Realized c) where
  equipment : Hilbert
  H : Hilbert
  split : Split x.H equipment H
  A : Spectrum equipment
  nonnegative : A.nonnegative
  free : ℝ → Unitary H H
  action : ∀ t v a, free t (split.pair v a) =
    split.pair (x.wait t v) (A.bounded (forward c.hbar t) a)

variable (P : Apparatus x)

def Apparatus.lab (M : Algebra x.H) : Algebra P.H :=
  generated ((P.split.left.pull '' M) ∪ Set.range P.split.right.pull)

/-- Interaction picture with a supplied time standard. Piecewise controls
use the integral equation on every complete prefix, including missed gates. -/
def Evolved (V : ℝ → Op P.H) (start stop : ℝ) (U : ℝ → Unitary P.H P.H) : Prop :=
  start ≤ stop ∧ (∀ t ∈ Set.Icc start stop, IsSelfAdjoint (V t)) ∧
    ∀ t ∈ Set.Icc start stop, ∀ v,
      let f := fun s => P.free (start-s) (V s (U s v))
      IntervalIntegrable f volume start t ∧
      P.free (start-t) (U t v) = v + (-Complex.I / c.hbar) • (∫ s in start..t, f s)

def TotalPrice (σ : State P.H) (e : ℝ) :=
  ∃ ρ τ, Reduced P.split.left.pull σ ρ ∧ Reduced P.split.right.pull σ τ ∧
    ρ.mean x.D.energy + τ.mean P.A ≤ ENNReal.ofReal e ∧ 0 ≤ e

def AtMostWork (V : ℝ → Op P.H) (Φ : Pull H P.H) (start stop base work : ℝ) :=
  ∃ U, Evolved P V start stop U ∧ ∀ t ∈ Set.Icc start stop,
    ∀ ρ : State H, ∃ σ, Reduced (Φ ∘ pullOp (U t)) ρ σ ∧
      TotalPrice P σ (base + work) ∧ |(σ.read (V t)).re| ≤ work

def Drive (V : ℝ → Op P.H) (start stop : ℝ) (Φ : Pull P.H P.H) :=
  ∃ U, Evolved P V start stop U ∧ Φ = pullOp (U stop)

def initializeStock (Φ : Pull H P.H) (ρ : State x.H) (A : Pull H P.equipment) :=
  IsChannel Φ ∧ IsChannel A ∧ ∀ X Y, Φ (P.split.left.pull X * P.split.right.pull Y) =
    ρ.read X • A Y

abbrev Mask := Finset (Fin 5)
def threeA : Mask := {0,1,2}
def threeB : Mask := {2,3,4}
def five : Mask := Finset.univ

theorem sharedThird : threeA ∩ threeB = {2} := by decide

end QG.ScalarModel
