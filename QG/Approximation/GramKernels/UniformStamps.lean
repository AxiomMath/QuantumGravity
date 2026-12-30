import QG.Approximation.GramKernels.SeparatedStamps

/-! One escape direction works for all pairs, all multiplicities and every mixed test at a stage. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson


variable {k j r : ℕ} {H : Hilbert} {c : Constants} {C : Continuum c.hbar}
    {L : LabelLists} {V : ActivePlane} {D : Dynamics H c.hbar} {ε : ℝ}

namespace Expansion.Coordinates

variable {E : Expansion (c := c) V D k} (g : E.Coordinates) (d : Levels k)

def region (T : Set Label) := T ∪ range (fun a : Σ i, g.Place i => g.point a.1 a.2)

theorem region_small {T : Set Label} (ht : L2Small T) :
    L2Small (g.region T) := ht.union (L2Small.finite (finite_range _))

theorem has_point (T : Set Label) (i a) : g.point i a ∈ g.region T :=
  Or.inr ⟨⟨i,a⟩,rfl⟩

theorem convergence {α : Type} {U : Ultrafilter α} {n : α → ℕ} {m : ℕ} {T : Set Label}
    (ht : L2Small T) (e : Escape (g.region T)) (hn : Tendsto n U atTop)
    (i t) {w : α → List Pulse} (hw : ∀ᶠ a in U, Pack T m (w a)) :
    Together U (fun a => (g.recipe (e.field (n a))).response d (fullForm c.hbar) i t (w a))
      (fun a => g.reduced d i t (w a)) := by
  simp only [g.response,reduced]
  apply Together.sum
  intro x
  apply Together.sum
  intro y
  apply Together.mul (Together.const _ _)
  have h := (e.limiting_pair c.quantum ht subset_union_left (g.has_point T i x)
    (g.has_point T t y) hn (color x.1) (color y.1)).entry hw
  simpa only [color_injective.eq_iff] using h

theorem uniform {T : Set Label} (ht : L2Small T) (e : Escape (g.region T))
    (m : ℕ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i t, ∀ w, Pack T m w →
      dist ((g.recipe (e.field n)).response d (fullForm c.hbar) i t w) (g.reduced d i t w) ≤ ε := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro t
  exact uniform_ultra (s := {w | Pack T m w}) fun U hn hw =>
    (g.convergence d ht e hn i t (w := Prod.snd) hw).close he

end Expansion.Coordinates
end QG.Approximation
