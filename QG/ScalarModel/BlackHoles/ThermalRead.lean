import QG.ScalarModel.BlackHoles.DetectorAxes

/-! Volume IV · Mode selection, arbitrary ordered dates, actual means and the trace norm on
a whole oscillator factor. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}

structure Bank (n : ℕ) where
  channel : Fin n → ModeIndex
  f : Fin n → Wave
  band : ∀ i, positiveBand (f i)
  gram : ∀ i j, channel i = channel j → waveGram (f i) (f j) = if i = j then 1 else 0

variable {n m : ℕ}
def Bank.count (B : Bank n) (j : ModeIndex) :=
  (Finset.univ.filter fun i => B.channel i = j).card

def compressed (B : Bank n) (E : Bank m) :=
  (∀ i, E.f i ∈ Submodule.span ℂ {f | ∃ j, B.channel j = E.channel i ∧ f = B.f j}) ∧
  (∀ j, E.count j ≤ B.count j ∧
    B.count j ≤ E.count j + if j.type = .polar then 100+2*j.degree else 0) ∧
  ∀ i, (B.channel i).type ≠ .polar → ∃ j, B.channel i = E.channel j ∧ B.f i = E.f j

abbrev MatrixN (n : ℕ) := Fin n → Fin n → ℂ
abbrev Law := ModeIndex → ℝ → ℝ

def normal (B : Bank n) (h : Law) (a b : ℝ) : MatrixN n :=
  fun i j => if B.channel i = B.channel j then
    ∫ k in Set.Ioi (0:ℝ), cis (-k*(b-a))*B.f i k*conj (B.f j k)*h (B.channel i) k
  else 0

def vectorAround (A : Spectrum x.H) (v : x.H.E) (r : ℝ) (y : x.H.E) :=
  Graph A.operator v (y + r • v) ∧ r = rawMean A v

structure Centred (T : OscFrame w (Fin n)) (U : Unitary x.H x.H) (v : x.H.E) where
  q : Fin n → x.H.E
  p : Fin n → x.H.E
  Q : Fin n → ℝ
  P : Fin n → ℝ
  entry : ∀ i, vectorAround (w.Φ (T.q i)) (U v) (Q i) (U (q i)) ∧
    vectorAround (w.Φ (T.p i)) (U v) (P i) (U (p i))

variable {T : OscFrame w (Fin n)} {U : Unitary x.H x.H} {v : x.H.E}
def Centred.b (h : Centred T U v) (i : Fin n) :=
  (Real.sqrt 2)⁻¹ • (h.q i + Complex.I • h.p i)
def Centred.create (h : Centred T U v) (i : Fin n) :=
  (Real.sqrt 2)⁻¹ • (h.q i - Complex.I • h.p i)

abbrev Phases (n : ℕ) := Fin n → ℂ
def circular (N : MatrixN n) (z : Phases n) :=
  Real.exp (-(∑ i, ‖z i‖^2)/4 -
    (∑ i, ∑ j, (z i * conj (z j) * N i j).re)/2)

def oscillatorW (T : OscFrame w (Fin n)) (z : Phases n) :=
  unitaryOp (w.W ((∑ i, (z i).re • T.q i) + ∑ i, (z i).im • T.p i))

def Gaussian (T : OscFrame w (Fin n)) (ρ : State x.H) (N : MatrixN n) :=
  ∀ z, ρ.read (oscillatorW T z) = circular N z

def onAlgebra {H : Hilbert} (M : Algebra H) (ρ σ : State H) (ε : ℝ) :=
  ∀ A ∈ M, ‖A‖ ≤ 1 → ‖ρ.read A-σ.read A‖ ≤ ε

def removeCentre (T : OscFrame w (Fin n)) (Q P : Fin n → ℝ) :=
  w.W ((∑ i, Q i • T.p i) - ∑ i, P i • T.q i)

def compared (y : Centred T U v) (N : MatrixN n) (ε : ℝ) :=
  ∃ ρ : State x.H, Gaussian T ρ N ∧ ∀ A ∈ T.axes Set.univ, ‖A‖ ≤ 1 →
    ‖ev (removeCentre T y.Q y.P (U v)) A - ρ.read A‖ ≤ ε

def oneDate (T : OscFrame w (Fin n)) (ρ : State x.H) (N : MatrixN n) (ε : ℝ) :=
  ∃ σ, Gaussian T σ N ∧ onAlgebra (T.axes Set.univ) ρ σ ε

def radiationRead (B : Bank n) (T : OscFrame w (Fin n)) (h : Law)
    (U : ℝ → Unitary x.H x.H) (v : x.H.E) (D ε : ℝ) : Prop :=
  let I := Set.Icc (-D) D
  ∃ (y : ∀ a ∈ I, Centred T (U a) v) (o : ∀ a ∈ I, Centred T (U a) x.o),
    (∀ a ha, compared (y a ha) (normal B h a a) ε) ∧
    ∀ a ha b hb i j,
      let A := y a ha
      let Z := y b hb
      let P := o a ha
      let Q := o b hb
      ‖⟪A.create i,Z.b j⟫_ℂ‖ ≤ ε ∧
      ‖⟪A.b i,Z.b j⟫_ℂ - ⟪P.b i,Q.b j⟫_ℂ - normal B h a b i j‖ ≤ ε

def runAt (x : Realized c) (L τ start : ℝ) (u : ℝ) := x.wait (L*(τ+u-start))

variable {P : Shape} {δ : ℝ} {g : Geometry P δ}
def measured (w : Field x) (B : Bank n) (H : Harmonics) (D : Surface g)
    (d : Windowed) (h : Law) (v : x.H.E) (start W Rd duration R ε : ℝ) :=
  let raw := fun i => rawAxis D H d W Rd (B.channel i) (B.f i)
  let L := length c R
  ∃ T : OscFrame w (Fin n), calibrates T L ε raw ∧
    radiationRead B T h (runAt x L D.τ start) v duration ε

end BH
end QG.ScalarModel
