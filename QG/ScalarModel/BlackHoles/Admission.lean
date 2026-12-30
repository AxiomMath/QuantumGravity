import QG.ScalarModel.BlackHoles.Contacts

/-! Volume V · Old travelling factor and ordered whole-span admission. One coherent clock
offset across the record. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace Driven
variable {d : Mesh} {s₀ : ℕ} {b : Radius} {p : Body.Calibration b}
variable (t : Schedule F d R s₀)

variable {A : Occupation B} {h : R ≥ A.first}
def arrival (A : Occupation B) (i : Bool) (R : ℝ) (h : R ≥ A.first) :=
  (A.cols i R h).atTime (loadTime R)

def graphDistance {K : Hilbert} (x : Realized c) (U V : Iso K x.H) (δ : ℝ) :=
  ∀ v, ‖v‖ ≤ 1 → ∃ y, Graph x.D.energy.operator (U v-V v) y ∧
    ‖U v-V v‖ + ‖y‖/c.mass ≤ δ

def orderBasis {K : Hilbert} {n : ℕ} (U : Iso (Dits n) K) (list : ℕ → K.E) :=
  Dense (Submodule.span ℂ (Set.range list) : Set K.E) ∧
  ∃ k : Fin n → ℕ, StrictMono k ∧ ∀ j,
    let P := projector U
    let E := ∑ i : Fin n, if i < j then QG.ScalarModel.outer (U (ket i)) (U (ket i)) else (0 : Op K)
    let y := fun m => P (list m) - E (list m)
    (∀ m < k j, y m = 0) ∧ y (k j) ≠ 0 ∧ U (ket j) = ‖y (k j)‖⁻¹ • y (k j)

structure Load (A : Occupation B) (i : Bool) (h : R ≥ A.first) (d : Mesh)
    (s₀ : ℕ) (ε δ : ℝ) where
  rounded : s₀ = startLevel d B i R
  frame : Sides x R
  old : ℕ
  rem : ℕ
  cost : max (Real.log old) (Real.log rem) ≤ (oldEntropy B.pair F i 120+ε)*R^2
  O : Iso (Dits old) frame.O
  P : Iso (Dits rem) frame.Z
  prior : ℕ → frame.Z.E
  order : orderBasis P prior
  H : Hilbert
  split : Split (Dits old) (Dits rem) H
  place : Iso H x.H
  physical : ∀ u v, place (split.pair u v) = x.J (frame.divide.pair (O u) (P v))
  ψ : Iso Letters H
  approach : graphDistance x (arrival A i R h) (place.comp ψ) δ
  weight : ∀ v y, ‖v‖ = 1 → ‖y‖ = 1 →
    (ev (ψ v) (split.right.pull (QG.ScalarModel.outer y y))).re ≤ Real.exp ((ε-oldEntropy B.pair F i 120)*R^2)
  cell : Fin rem → ℝ
  τ : ℝ
  widths : τ ∈ Set.Ioc (0:ℝ) (1/2048) ∧
    ∀ v, ‖v‖ = 1 →
      (∑ j : Fin rem, (cell j-massLevel d R s₀)^2 * (ev (ψ v) (split.right.pull (diag j))).re) ≤ R^(2*ε)
  W : Iso (Dits rem) (Level d R s₀)

variable {ε δ : ℝ} (L : Load A i h d s₀ ε δ)
def Load.phaseAt (ρ : ℝ) : Op (Dits L.rem) :=
  ∑ j : Fin L.rem, cis (ρ*(L.cell j-massLevel d R s₀)) • diag j

def Load.coeff (v : Letters.E) (a : Fin L.old) (r : Fin (D d R s₀)) (ρ : ℝ) :=
  ∑ j : Fin L.rem, ⟪ket r, L.W (L.phaseAt ρ (ket j))⟫_ℂ *
    ⟪L.split.pair (ket a) (ket j),L.ψ v⟫_ℂ

def Load.amplitudes (z : Draw t) (v : Letters.E) (a : Fin L.old)
    (π : Path t) (r : ℕ) (ρ : ℝ) :=
  ∑ j : Fin (D d R s₀), amplitude t z π j.val r * L.coeff v a j ρ

def soft (x : Realized c) (R ζ : ℝ) (v : x.H.E) :=
  ∀ n : ℕ, ∀ᵐ k ∂volume, (2*⌈loan ζ R⌉₊ < n ∨
    ∃ i : Fin n, 3*bandwidth R < frequency c (k i)) → x.F.wave n v k = 0

structure Housing (M : Body.Assignment f p) (d : Mesh) (R : ℝ) (s₀ : ℕ) (C δ : ℝ) where
  energy : Spectrum x.H
  correction : Op x.H
  tune : 0 ≤ correction ∧ ‖correction‖ ≤ C*loan d.ζ R^(-3/2:ℝ) ∧
    ∀ v y, Graph energy.operator v y ↔
      Graph x.D.energy.operator v (c.mass • (y-correction v))
  V : ∀ s, (Level d R s).E → x.H.E → x.H.E
  onRow : ∀ s ≤ s₀, ∀ u v, soft x R d.ζ v → M.P false (V s u v) = V s u v
  orthogonal : ∀ s ≤ s₀, ∀ a ≤ s₀, ∀ u w v y, soft x R d.ζ v → soft x R d.ζ y →
    (s ≠ a → ⟪V s u v,V a w y⟫_ℂ = 0) ∧
    ∀ g, ⟪V s u v,V s g y⟫_ℂ = ⟪u,g⟫_ℂ * ⟪v,y⟫_ℂ
  adjusted : ∀ s ≤ s₀, ∀ u v y, soft x R d.ζ v → Graph x.F.energy.operator v (c.mass • y) →
    ∃ a, Graph energy.operator (x.J (V s u v)) a ∧
      ‖a - x.J (raised d R s • V s u v + V s u y)‖ ≤ δ*‖u‖*‖v‖

def cellTest (M : Body.Assignment f p) (C : ℝ) :=
  let width := C*R^(-5/3+2*L.τ)
  ∀ j : Fin L.rem, ∀ v,
    let y := L.frame.divide.pair (L.O v) (L.P (ket j))
    M.P true y = y ∧ ∃ f₀ d₀, Graph M.table.operator y f₀ ∧
      Graph (B.prices.travelling R).operator y d₀ ∧ ‖f₀-d₀-L.cell j • y‖ ≤ width*‖v‖
end Driven

end BH
end QG.ScalarModel
