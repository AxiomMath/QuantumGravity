import QG.ScalarModel.ScalarTests

/-! Countably interleaved physical widths and separated radial launches. See
`sp:I:sec:widthflight`, `sp:I:eq:carriersine` and `sp:I:eq:entryI`. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
open scoped Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

open QG.ScalarModel

namespace FixedWidthList
def dense (P : ℕ → Shape) :=
  ∀ T : Shape, ∃ a > (0:ℝ), ∀ n : ℕ, ∀ ε > (0:ℝ), ∃ i,
    tsupport (P i).P ⊆ Set.Icc a (1-a) ∧
    ∀ j ≤ n, ∀ t, |iteratedDeriv j ((P i).P) t - iteratedDeriv j T.P t| < ε

def sine (P : Shape) (w d u e : ℝ) :=
  let b := ∫ t, cis (e*w*u/d*t)*P.P t
  (w^(3/2:ℝ)*Real.sqrt u*e*(d^(-2:ℤ)+e) : ℝ)*b/(2*Complex.I*Real.sqrt Real.pi)

def intensity (P : Shape) (w d u : ℝ) :=
  ‖sine P w d u 1‖^2+‖sine P w d u (-1)‖^2

structure ListData (a : Pair J) where
  P : ℕ → Shape
  profiles : dense P ∧ ∀ i, a.P i ∈ Set.range P
  order : ℕ → ℕ × QG.ScalarModel.Width
  repeated : ∀ i W, ∃ᶠ n in atTop, order n = (i,W)
  A : ℕ → ℝ
  launch : StrictMono A ∧ (∀ i, 4 < A i) ∧ Tendsto A atTop atTop
  p : ℕ → ℝ
  radius : ∀ i, p i ∈ Set.Ioc 0 (A i)
  edge : ℝ
  I : Set ℝ
  window : ∃ u v, I = Set.Ioo u v ∧ 0 < u ∧ u < v ∧ v < edge
  soft : ∀ i, ∀ W : QG.ScalarModel.Width, ∀ d ≥ (1:ℝ),
    (∫ u in Set.Ioo 0 edge, u*intensity (P i) W.val d u) < 1/8

variable {a : Pair J} (b : ListData a) (w : Field x)

def ratio (i : ℕ) :=
  (∫ u in b.I, intensity (b.P (b.order i).1) (b.order i).2.val (b.A i/b.p i) u) / b.p i

def loads :=
  (∀ i, 0 < ratio b i ∧ 2*ratio b (i+1) ≤ ratio b i) ∧
  ∀ i, ∀ ε > (0:ℝ), ∀ᶠ R : ℝ in atTop, ∃ C > (0:ℝ),
    ∃ y : Reference (b.P (b.order i).1) ((b.order i).2.val/R) J C,
      conserved y w R (b.A i) ∧ ‖bare y w R (b.A i)‖ = 1 ∧
        |(y.evolution.D (y.evolution.launch (b.A i))).joinR-b.p i| ≤ ε

theorem sameWidth (W : QG.ScalarModel.Width) (i : Bool) :
    ∃ᶠ n in atTop, b.P (b.order n).1 = a.P i ∧ (b.order n).2 = W := by
  obtain ⟨j, hj⟩ := b.profiles.2 i
  exact (b.repeated j W).mono fun n h => by rw [h]; exact ⟨hj, rfl⟩

end FixedWidthList

end BH

end QG.ScalarModel
