import QG.ScalarModel.Information

/-! Finite physical oscillator factors, their number columns, openings, records and accessibility. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
variable {c : Constants} {x : Realized c} {H K L : Hilbert} {ι α : Type} [Fintype ι] [Fintype α]

structure Columns (H : Hilbert) (ι : Type) where
  rem : Hilbert
  V : ι → Iso rem H
  orthogonal : ∀ i j, i ≠ j → ∀ v u, ⟪V i v, V j u⟫_ℂ = 0
  total : Dense (Submodule.span ℂ (⋃ i, Set.range (V i)) : Set H.E)

def Columns.read (T : Columns H ι) (ρ : State H) (i j : ι) :=
  ρ.read ((T.V i).toContinuousLinearMap.comp (T.V j).toContinuousLinearMap.adjoint)

def Columns.marginal (T : Columns H ι) (ρ : State H) (σ : State (Register ι)) : Prop :=
  ∀ i j, σ.read (mu i j) = T.read ρ i j

def Shift (q p : ι → Amp) : Prop :=
  (∀ i, Amplitude (q i) ∧ Amplitude (p i)) ∧
    ∀ i j, (pairAmp (q i) (q j)).im = 0 ∧ (pairAmp (p i) (p j)).im = 0 ∧
      2 * (pairAmp (q i) (p j)).im = if i = j then 1 else 0

def changeNumber (a : ι → ℕ) (i : ι) (k : ℕ) := Function.update a i k

structure OscFrame (w : Field x) (ι : Type) extends Columns x.H (ι → ℕ) where
  q : ι → Amp
  p : ι → Amp
  skew : Shift q p
  numbers : ∀ i a v,
    let plus := Real.sqrt ((a i : ℝ)+1) • V (changeNumber a i (a i+1)) v
    let minus := Real.sqrt (a i) • V (changeNumber a i (a i-1)) v
    Graph (w.Φ (q i)).operator (V a v) ((Real.sqrt 2)⁻¹ • (plus+minus)) ∧
    Graph (w.Φ (p i)).operator (V a v) ((Complex.I / Real.sqrt 2) • (plus-minus))

variable {w : Field x}

def OscFrame.axes (T : OscFrame w ι) (I : Set ι) : Algebra x.H :=
  generated {B | ∃ i ∈ I, ∃ a b : ℝ, B = unitaryOp (w.W (a • T.q i + b • T.p i))}

def OscFrame.check (T : OscFrame w ι) (D : Set (ι → ℕ)) (P : Op x.H) : Prop :=
  ∀ a v, P (T.V a v) = if a ∈ D then T.V a v else 0

def OscFrame.blank (T : OscFrame w ι) (ρ : State x.H) : Prop :=
  ∀ B, ρ.read B = ∑' a, ev (T.V 0 ((T.V a).toContinuousLinearMap.adjoint x.o)) B

def StationAxes (T : OscFrame w ι) (d : ℝ) (f : ι → Slice) : Prop :=
  0 < d ∧ (∀ i j, flat (f i) (f j) = if i = j then 1 else 0) ∧
  ∀ i, T.q i = Real.sqrt (c.hbar / d) • amplitude c.hbar (0,f i) ∧
    T.p i = -Real.sqrt (c.hbar*d) • amplitude c.hbar (f i,0)

def SliceSupport (f : Slice) (O : Set Space3) :=
  tsupport f.2 ⊆ O ∧ ∀ i j, tsupport (f.1.val i j) ⊆ O

def supportedLabels (x : Realized c) (O : Set Space3) : Algebra x.H :=
  generated {B | ∃ z, SliceSupport z.1 O ∧ SliceSupport z.2 O ∧ B = unitaryOp (x.kick z)}

/-- Pure columns of an isometric opening on a prescribed stock. The input
basis is independent of every state of the installation. -/
structure Supply (ι : Type) [Fintype ι] (H K : Hilbert) where
  enter : ι → Iso H K
  distinct : ∀ i j, i ≠ j → ∀ v u, ⟪enter i v, enter j u⟫_ℂ = 0
  stock : State H
  output : Channel (Register ι) K
  independent : ∀ i j A,
    ⟪ket i, output.pull A (ket j)⟫_ℂ =
      stock.read ((enter i).toContinuousLinearMap.adjoint.comp (A.comp (enter j).toContinuousLinearMap))

def Supply.localAt (U : Supply ι H L) (J : Split H K L) (M : Algebra H) : Prop :=
  ∀ B ∈ commutant M, ∀ i v, U.enter i (B v) = J.left.pull B (U.enter i v)

def DataExtract (U : Columns H ι) (Φ : Pull H (Register ι)) : Prop :=
  IsChannel Φ ∧ ∀ i j u v B,
    ⟪U.V i u, Φ B (U.V j v)⟫_ℂ = ⟪ket i,B (ket j)⟫_ℂ * ⟪u,v⟫_ℂ

def VacuumRestriction (x : Realized c) (Φ : Pull x.H K) (σ : State K) :=
  ∀ B, σ.read B = ev x.o (Φ B)

def FullFlags {A B : Hilbert} (U : Supply ι H L) (J : Split H K L)
    (R : Split A K B) (D : Pull H A) (Φ : Pull (Register ι) B) : Prop :=
  IsChannel D ∧ IsChannel Φ ∧ ∀ P Q, Φ (R.left.pull P * R.right.pull Q) =
    U.output.pull (J.left.pull (D P) * J.right.pull Q)

end QG.ScalarModel
