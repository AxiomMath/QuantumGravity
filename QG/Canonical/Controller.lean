import QG.ScalarModel.LabEnclosures
import QG.Canonical.Programs

/-! Volume III · The controller propagates a failure from the first register. One band acts
on every calibration preset. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
open scoped Classical Matrix.Norms.Frobenius
namespace QG.Canonical
open QG.ScalarModel

section LabGates
namespace Timing
open QG.ScalarModel.Lab
variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}

variable {A : OscFrame w ι} (D : Ordinary A)

def does (V : Unitary x.H x.H) : Step ι → Prop
  | .transfer I J => ∀ a v, V (D.V a v) =
      D.V (exchangeOne (I true) (J true) (exchangeOne (I false) (J false) a)) v
  | .detect b I J => ∃ U : Bool → Unitary x.H x.H, V = (U false).trans (U true) ∧
      ∀ s a v, U s (D.V a v) = pointer D (b s) (I s) (J false s) a v
  | .copy J => ∀ a v, V (D.V a v) =
      D.V (propagate (J false true) (J true true)
        (propagate (J false false) (J true false) a)) v

end Timing

end LabGates

section LabDrive
namespace Timing
open QG.ScalarModel.Lab
variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}

variable [Fintype ι] {A : OscFrame w ι}

def logGate (D : Ordinary A) (m : Step ι) (K : Op x.H) :=
  IsSelfAdjoint K ∧ ‖K‖ ≤ Real.pi ∧
  ∃ V : Unitary x.H x.H, does D V m ∧ NormedSpace.exp ((-Complex.I) • K) = unitaryOp V ∧
    ∀ v, V v = v → K v = 0

structure Circle (D : Ordinary A) (S ε : ℝ) (y : Means ι)
    (g : List (Step ι)) (times : List (ℝ × ℝ)) where
  matched : times.length = g.length
  K : Fin g.length → Op x.H
  gates : ∀ i, logGate D (g.get i) (K i)
  rate : Fin g.length → ℝ → ℝ
  smooth : ∀ i, slotRate S (times.get (Fin.cast matched.symm i)) (rate i)
  cutoff : ℝ → ℝ
  clipped : clip cutoff
  B : ℝ → Op x.H
  periodic : Function.Periodic B 16
  regular : (∀ k : ℕ, ContDiff ℝ k B) ∧ ∀ t, IsSelfAdjoint (B t)
  step : ∀ t ∈ Set.Icc (-1:ℝ) 4, B t =
    (∑ i, rate i t • K i) +
    ∑ i, deriv (y i) t • (w.freeΦ (A.p i)).bounded (fun p => ↑(cutoff p))
  Δ : ℝ
  narrow : 0 < Δ ∧ Δ < 1 ∧ ∀ u, 5*Δ*‖deriv B u‖ ≤ ε
  ψ : ℝ → ℂ
  pulse : (∀ k : ℕ, ContDiff ℝ k ψ) ∧
    tsupport ψ ⊆ Set.Ioo (-1-Δ) (-1+Δ) ∧ (∫ u, ‖ψ u‖^2) = 1

variable {D : Ordinary A} {S ε : ℝ} {y : Means ι} {g : List (Step ι)} {l : List (ℝ × ℝ)}
variable (C : Circle D S ε y g l) {r : ℕ}

def Circle.initial (a : Frequency r) :=
  (∫ t in (-8:ℝ)..8, cis (-ω a*t)*C.ψ t)/4

def Circle.weight (r : ℕ) := Real.sqrt (∑ k : Frequency r, ‖C.initial k‖^2)

/-- In the orthonormal basis exp(i ω t)/4 of the circle. -/
def Circle.entry (a b : Frequency r) :=
  (if a = b then ω b • (1 : Op x.H) else 0) +
  (16:ℝ)⁻¹ • (∫ t in (-8:ℝ)..8, cis ((ω b - ω a)*t) • C.B t)

end Timing

end LabDrive

section LabClock
namespace Timing
open QG.ScalarModel.Lab
variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}

variable [Fintype ι] {A : OscFrame w ι}

structure DialBank (x : Realized c) (r : ℕ) where
  f : Preset → Frequency r → Amp
  smooth : ∀ s k, Annular (f s k) ∧ TensorOnly (f s k)
  distinct : ∀ s k u l,
    pairAmp (f s k) (f u l) = (if s = u ∧ k = l then 1 else 0) ∧
    pairAmp (f s k) (realMate (f u l)) = 0
  Q : Op x.H
  finite : IsSelfAdjoint Q ∧ Q * Q = Q ∧ Module.Finite ℂ (LinearMap.range Q.toLinearMap) ∧
    ∀ v, finitePacket x (Q v)
  V : Preset → Frequency r → Op x.H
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

def blockClock (d : Op x.H) (s : Preset) :=
  1 - ε ≤ C.weight r ∧ 0 < C.weight r ∧
    ∀ k v, d (B.V s k v) = ∑ l, B.V s l (C.entry l k (B.Q v))

def startClock (s : Preset) (v : x.H.E) :=
  ∑ k : Frequency r, (C.initial k / C.weight r) • B.V s k v

theorem noMixing {d : Op x.H} (s u : Preset) (h : u ≠ s)
    (k l : Frequency r) (v : x.H.E) (c : blockClock B C d s) :
    (B.V u k).adjoint (d (B.V s l v)) = 0 := by
  rw [c.2.2, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  change ((B.V u k).adjoint * B.V s i) _ = _
  rw [B.orthogonal]
  simp [h]

end Timing

end LabClock

section LabCompression
namespace Timing
open QG.ScalarModel.Lab
variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}

variable {j : ℕ}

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

/-- Projection is after propagation. The common fast phase includes
the initial interval from -S and any backwards flights. -/
def costThrough (q : ℕ) (a : ℝ) (v : ℕ → x.H.E) (u : ℕ → Forty → x.H.E) :=
  ∃ b : ℕ → x.H.E, (∀ h, highColumn U.labels (u h) (b h)) ∧
    (∀ h, ‖U.P (b h)-b h‖ ≤ (physicalS j)^(-2:ℤ)) ∧
    (∑' h, ENNReal.ofReal (‖U.P (b h)-b h‖^2)) ≤
      ENNReal.ofReal ((physicalS j)^(-4:ℤ)) ∧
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

end Timing

end LabCompression

section LabHistory
namespace Timing
open QG.ScalarModel.Lab
variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}

variable {A : OscFrame w ι} {D : Ordinary A} {L : Pilot ι}

variable {o : Opening A} {W : Dials A L} {n j : ℕ} {S t ε : ℝ} {tag : ℤ}

variable (U : StockBand A j ε)

def lowColumn (τ : State x.H) (a : ℝ) (i : ℕ) (X : Forty) :=
  packet U.E j X • lowWait U X (a+physicalS j) (τ.vec i)

def before (q : ℕ) (t : ℝ) (ρ τ : State x.H) :=
  ∀ a ∈ Set.Icc (-physicalS j) t, costThrough U q a
    (bareColumn ρ j a) (lowColumn U τ a)

def operated (q : ℕ) (endTime : ℝ) (ρ τ : State x.H)
    (E : Compared U.D o W n (physicalS j) tag t) :=
  ∀ l f, ∀ a ∈ Set.Icc t endTime,
    let v := fun i => x.wait (c.length*(a-t)) (Lab.branch o l f (bareColumn ρ j t i))
    let u := fun i X => lowWait U X (a-t) (E.row l f (lowColumn U τ t i X))
    costThrough U q a v u ∧
    ∀ l' f', ∀ b ∈ Set.Icc (-physicalS j) t,
      costThrough U q b
        (fun i => x.wait (c.length*(b-t))
          ((Lab.branch o l' f').adjoint (x.wait (c.length*(t-a)) (v i))))
        (fun i X => lowWait U X (b-t)
          ((E.row l' f').adjoint (lowWait U X (t-a) (u i X))))

end Timing

end LabHistory

section LabEnclosures
namespace Timing
open QG.ScalarModel.Lab
variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}

variable {d j r : ℕ}

variable (Z : Aperture w j d)

def approximates (A : OscFrame w ι) (B : DialBank x r) (ε : ℝ) :=
  let close := fun f => normAmp (projectOn Z.f f - f) ≤ ε
  (∀ i, close (A.q i) ∧ close (A.p i)) ∧
    ∀ s k, close (B.f s k) ∧ close (realMate (B.f s k))

end Timing

end LabEnclosures

end QG.Canonical
