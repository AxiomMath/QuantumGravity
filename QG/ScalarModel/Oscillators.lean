import QG.ScalarModel.Observables

/-! Volume I · Scalar label space, projections and systems. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

abbrev Axis := Fin 3
abbrev Test := SchwartzMap Space3 ℝ
abbrev TensorTest := Axis → Axis → Test

def axis (i : Axis) : Space3 := EuclideanSpace.single i 1

def partialD (f : Space3 → ℝ) (i : Axis) (x : Space3) : ℝ :=
  fderiv ℝ f x (axis i)

/-- The three conditions are linear. Taking the real span gives the submodule
structure with the induced product Schwartz topology. -/
def transverseTraceless : Submodule ℝ TensorTest :=
  Submodule.span ℝ {q | (∀ i j, q i j = q j i) ∧
    (∀ x, ∑ i, q i i x = 0) ∧ ∀ j x, ∑ i, partialD (q i j) i x = 0}

abbrev TT := ↥transverseTraceless
abbrev Slice := TT × Test
abbrev Label := Slice × Slice

def flat (u v : Slice) : ℝ :=
  ∫ x : Space3, u.2 x * v.2 x + ∑ i, ∑ j, u.1.val i j x * v.1.val i j x

def sigma (z w : Label) : ℝ := flat z.1 w.2 - flat z.2 w.1

structure Modes where
  tensor : ℕ → TT
  scalar : ℕ → Test
  independentG : LinearIndependent ℝ tensor
  independentS : LinearIndependent ℝ scalar
  fullG : Dense (Submodule.span ℝ (Set.range tensor) : Set TT)
  fullS : Dense (Submodule.span ℝ (Set.range scalar) : Set Test)

def Modes.span (m : Modes) (g s : ℕ) : Submodule ℝ Slice :=
  Submodule.span ℝ ((Set.range fun i : Fin g => (m.tensor i.val, (0 : Test))) ∪
    (Set.range fun j : Fin s => ((0 : TT), m.scalar j.val)))

abbrev Coord (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Osc (d : ℕ) := ↥(Lp ℂ 2 (volume : Measure (Coord d)))

structure Resolution (g s : ℕ) where
  modes : Modes
  frame : Fin (g + s) → Slice
  ortho : ∀ i j, flat (frame i) (frame j) = if i = j then 1 else 0
  initial : Submodule.span ℝ (Set.range frame) = modes.span g s

variable {g s : ℕ} {H : Hilbert} {hbar : ℝ}

def Resolution.project (B : Resolution g s) (u : Slice) : Coord (g+s) :=
  WithLp.toLp 2 fun i => flat (B.frame i) u

def Resolution.skew (B : Resolution g s) (z w : Label) : ℝ :=
  ⟪B.project z.1, B.project w.2⟫_ℝ - ⟪B.project z.2, B.project w.1⟫_ℝ

/-- All spectral data refer to the same bounded system, including the sign of
time evolution. The finite and limiting fields have maximal Stone domains. -/
structure Dynamics (H : Hilbert) (hbar : ℝ) where
  S : System Label H.E hbar
  energy : Spectrum H
  positive : energy.nonnegative
  zero : Graph energy.operator S.vacuum 0
  wait : ∀ t v, S.act (.wait t) v = energy.bounded (forward hbar t) v
  field : Label → Spectrum H
  stone : ∀ z, Stone (field z) (fun b => S.act (.disp (b • z)))

def Dynamics.displaced (D : Dynamics H hbar) (z : Label) : H.E :=
  D.S.act (.disp z) D.S.vacuum

def Dynamics.configuration (D : Dynamics H hbar) (f : Slice) : PartialOp H :=
  (D.field (0, f)).mult fun e => (hbar * e : ℝ)

def Dynamics.momentum (D : Dynamics H hbar) (f : Slice) : PartialOp H :=
  (D.field (f, 0)).mult fun e => (-hbar * e : ℝ)

def Dynamics.simple (D : Dynamics H hbar) : Prop :=
  ∀ v, Graph D.energy.operator v 0 → ∃ c : ℂ, v = c • D.S.vacuum

/-- No simplicity hypothesis on a regulated ground. The unshifted operator
is arbitrary subject to an attained lower bound and exact subtraction. -/
structure Oscillator (H : Hilbert) (hbar : ℝ) (g s : ℕ) where
  dyn : Dynamics H hbar
  B : Resolution g s
  coord : H.E ≃ₗᵢ[ℂ] Osc (g+s)
  skew : dyn.S.sigma = B.skew
  schrodinger : ∀ z v, ∀ᵐ x : Coord (g+s) ∂volume,
    coord (dyn.S.act (.disp z) v) x =
      Complex.exp (Complex.I *
        (⟪B.project z.2, x - (2 : ℝ)⁻¹ • B.project z.1⟫_ℝ / hbar : ℝ)) *
      coord v (x - B.project z.1)
  raw : PartialOp H
  bottom : ℝ
  selfAdjoint : IsSelfAdjoint raw
  lower : ∀ v : raw.domain, bottom * ‖(v : H.E)‖ ^ 2 ≤ (⟪(v : H.E), raw v⟫_ℂ).re
  attained : Graph raw dyn.S.vacuum (bottom • dyn.S.vacuum)
  shifted : ∀ v w, Graph dyn.energy.operator v w ↔ Graph raw v (w + bottom • v)
  formVectors : ∀ z, dyn.displaced z ∈ dyn.energy.root.domain

structure Arrays (hbar : ℝ) where
  grid : Grid
  H : grid.Index → Hilbert
  osc : ∀ i, Oscillator (H i) hbar (grid.g i) (grid.s i)
  pairing : ∀ z w, Tendsto (fun i => (osc i).dyn.S.sigma z w) grid.tail (𝓝 (sigma z w))

def Arrays.net (A : Arrays hbar) : WordNet Label hbar where
  grid := A.grid
  H := A.H
  S i := (A.osc i).dyn.S
  sigma := sigma
  pairing := A.pairing

theorem physicalK1 {A : Arrays hbar} {k : Gram Label} (h : K1 A.net k)
    (v : (boundedLimit h).Space) :
    Continuous fun z : Label => (boundedLimit h).act (.disp z) v :=
  (orbitTest h v).1

end QG.ScalarModel
