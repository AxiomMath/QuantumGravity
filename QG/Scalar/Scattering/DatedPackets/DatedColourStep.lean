import QG.Scalar.Scattering.Products.OrderedFinite
import QG.Scalar.Scattering.Collision.Generators.CountAnalytic

/-! A generator step on the shrinking energy and fixed number windows.
The total function records graph values for finite iteration. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ContDiff

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition Spectral

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {G : Spectrum x.H}

open scoped Classical

def datedColourApply {H : Hilbert} (G : Spectrum H) (v : H.E) : H.E :=
  if h : v ∈ G.operator.domain then G.operator ⟨v,h⟩ else 0

theorem datedColourApply_eq {H : Hilbert} {A : Spectrum H} {v y : H.E}
    (h : Graph A.operator v y) : datedColourApply A v = y := by
  obtain ⟨hv,rfl⟩ := h
  rw [datedColourApply, dite_eq_left hv]

/-- Surviving occupations come from an adjacent positive sector. -/
def DatedColourAdjacent {H : Hilbert} (S : Sectors H) (v y : H.E) : Prop :=
  ∀ a, orderedCount S a y ≠ 0 →
    ∃ b, orderedCount S b v ≠ 0 ∧ ∃ l : ℕ, (a = 2+l ∧ b = 1+l) ∨ (a = 1+l ∧ b = 2+l)

/-- Joint graph, occupation, energy and weight estimates before exponentiation. -/
def DatedColourStep (x : Realized c) (S : Sectors x.H) (G : Spectrum x.H) : Prop :=
  ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ L : ℝ in atTop,
    ∀ v, v ∈ orderedLow S m → boundedEnergy x (c.hbar * (1/L)) v →
      let y := datedColourApply G v
      Graph G.operator v y ∧ y ∈ orderedLow S (m+1) ∧
      boundedEnergy x (c.hbar * L ^ (-1+ε)) y ∧ ‖y‖ ≤ L ^ (-1+ε) * ‖v‖ ∧
      DatedColourAdjacent S v y

end QG.Scalar.Scattering
