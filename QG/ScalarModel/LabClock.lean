import QG.ScalarModel.LabDrive

/-! Volume III · Ordered clock compression and its input stock. Opposite sectors carry the
conjugate operator. A single TT quantum selects a clock mode. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace Lab
variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}

variable [Fintype ι] {A : OscFrame w ι}

structure DialBank (x : Realized c) (r : ℕ) where
  f : Program → Frequency r → Amp
  smooth : ∀ s k, Annular (f s k) ∧ TensorOnly (f s k)
  distinct : ∀ s k u l,
    pairAmp (f s k) (f u l) = (if s = u ∧ k = l then 1 else 0) ∧
    pairAmp (f s k) (realMate (f u l)) = 0
  Q : Op x.H
  finite : IsSelfAdjoint Q ∧ Q * Q = Q ∧ Module.Finite ℂ (LinearMap.range Q.toLinearMap) ∧
    ∀ v, finitePacket x (Q v)
  V : Program → Frequency r → Op x.H
  one : ∀ s k v, excite x (f s k) (Q v) (V s k v)
  orthogonal : ∀ s k u l, (V s k).adjoint * V u l =
    if s = u ∧ k = l then Q else 0
  reverse : ∀ s k u l v, (V s k).adjoint (x.θ.boundary.symmetry.mate (V u l v)) = 0

variable {r : ℕ} (B : DialBank x r)

def clockPlane (A : OscFrame w ι) :=
  ∀ s k i, pairAmp (B.f s k) (A.q i) = 0 ∧ pairAmp (B.f s k) (A.p i) = 0 ∧
    pairAmp (realMate (B.f s k)) (A.q i) = 0 ∧ pairAmp (realMate (B.f s k)) (A.p i) = 0

def conjugateRows (d : Op x.H) :=
  let m := x.θ.boundary.symmetry.mate
  IsSelfAdjoint d ∧ (∀ u, d (m u) = m (d u)) ∧
    (∀ u, d (x.θ.boundary.symmetry.sign u) = x.θ.boundary.symmetry.sign (d u)) ∧
    ∀ u, (∀ s k, (B.V s k).adjoint u = 0 ∧ (B.V s k).adjoint (m u) = 0) → d u = 0

variable {D : Ordinary A} {S ε : ℝ} {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)}
variable (C : Circle D S ε y g t)

def blockClock (d : Op x.H) (s : Program) :=
  1 - ε ≤ C.weight r ∧ 0 < C.weight r ∧
    ∀ k v, d (B.V s k v) = ∑ l, B.V s l (C.entry l k (B.Q v))

def startClock (s : Program) (v : x.H.E) :=
  ∑ k : Frequency r, (C.initial k / C.weight r) • B.V s k v

/-- Number zero on the working factor and the old marginal on
the remaining modes before shifting the pilots. -/
def startingAxes (D : Ordinary A) (ρ : State x.H) :=
  ∀ T, ρ.read T = ∑' a, ev (D.V 0 ((D.V a).toContinuousLinearMap.adjoint x.o)) T

def pilotShift (A : OscFrame w ι) (y : Means ι) :=
  x.F.D (∑ i, (-y i (-1)) • A.p i)

def prepared (s : Program) (τ : State x.H) :=
  ∃ σ, startingAxes D σ ∧
    (∑' j, ENNReal.ofReal (‖τ.vec j - startClock B C s (pilotShift A y (σ.vec j))‖^2)) ≤
      ENNReal.ofReal (ε^2)

theorem noMixing {d : Op x.H} (s u : Program) (h : u ≠ s)
    (k l : Frequency r) (v : x.H.E) (c : blockClock B C d s) :
    (B.V u k).adjoint (d (B.V s l v)) = 0 := by
  rw [c.2.2, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  change ((B.V u k).adjoint * B.V s i) _ = _
  rw [B.orthogonal]
  simp [h]

end Lab

end QG.ScalarModel
