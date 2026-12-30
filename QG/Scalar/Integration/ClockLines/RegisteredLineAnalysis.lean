import QG.Scalar.Integration.ClockLines.RegisteredLineExtraction
import QG.Scalar.Integration.ClockLines.RegisteredLineIntervals
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOrdering

/-! The stopped Fourier transform acts on each signed interval before
the two parity reads. All open bands use one ordering on the original
label measure. -/

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped Classical

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open Canonical.MovingProduct (Cell)
open QG.Scalar.Binding.GlobalTableSpectrum (floor)
open QG.Scalar.Binding.OccupiedAnalysis (Ordered)
open QG.Scalar.Binding.OccupiedScreen (Carrier)
open QG.Scalar.Binding.OccupiedSynthesis (E)

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable (Z : RegisteredClockBlocks) {c : Constants} {n : ℕ} (x : Realized c)
    (μ : Measure Front.Fine) [SFinite μ] (R : Split x.H x.H x.H) (b : Radius)
    (A : Ordered x.H μ n)
    (U : ∀ j, Z.s.floor ≤ j → Bool → (Z.H j).E →L[ℂ] Carrier x μ)

private def liveLine (a : Cell) (hj : Z.s.floor ≤ a.dyad)
    (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty) : Between (Z.H a.dyad) (E c n a) :=
  let axes := A {a with parity := false} rfl ha.1 ha.2
  (lineCoefficient x μ R a b.b (axes.read a.parity) (floor n)).comp
    ((U a.dyad hj a.positive).comp (Z.markedInterval a))

/-- Zero on the inactive dyads and empty bands. Both parities on a
live band use the very same ordered axes and the same stopped read. -/
def orderedLine (a : Cell) : Between (Z.H a.dyad) (E c n a) :=
  if h : Z.s.floor ≤ a.dyad ∧ floor n ≤ a.scaleIndex ∧ a.band.Nonempty then
    Z.liveLine x μ R b A U a h.1 h.2
  else 0

theorem orderedLine_interval (a : Cell) (v : (Z.H a.dyad).E) :
    Z.orderedLine x μ R b A U a (Z.markedInterval a v) = Z.orderedLine x μ R b A U a v := by
  unfold orderedLine
  split
  · rename_i ha
    have twice : Z.markedInterval a (Z.markedInterval a v) = Z.markedInterval a v :=
      DFunLike.congr_fun (Z.markedInterval_project a).isIdempotentElem.eq v
    let axes := A {a with parity := false} rfl ha.2.1 ha.2.2
    exact congrArg (lineCoefficient x μ R a b.b (axes.read a.parity) (floor n))
      (congrArg (U a.dyad ha.1 a.positive) twice)
  · simp only [zero_apply]

private def lineWeight (j : ℕ) (u : (Z.H j).E) (a : Cell) : ℝ :=
  ‖if ha : a.dyad = j then Z.orderedLine x μ R b A U a
    (cast (congrArg (fun k => (Z.H k).E) ha.symm) u) else 0‖

private theorem orderedLine_parity (j : ℕ) (hj : Z.s.floor ≤ j)
    (u : (Z.H j).E) (a : Cell) (h : a.dyad = j) :
    let g := Z.lineWeight x μ R b A U j u
    g {a with parity := false} ^ 2 + g {a with parity := true} ^ 2 ≤
      ‖lineMask x μ a (U j hj a.positive (Z.markedInterval ⟨j,a.positive,false,0⟩ u))‖ ^ 2 := by
  subst j
  simp only [lineWeight, dite_true, cast_eq]
  let v := U a.dyad hj a.positive (Z.markedInterval a u)
  by_cases ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty
  · let axes := A {a with parity := false} rfl ha.1 ha.2
    have live (p : Bool) :
        Z.s.floor ≤ ({a with parity := p} : Cell).dyad ∧
        floor n ≤ ({a with parity := p} : Cell).scaleIndex ∧
        ({a with parity := p} : Cell).band.Nonempty := ⟨hj, ha⟩
    rw [orderedLine, dite_eq_left (live false), orderedLine, dite_eq_left (live true)]
    exact lineCoefficient_parity x μ R a b.b (axes.read false) (axes.read true)
      (QG.Scalar.Binding.OccupiedBasis.read_orthogonal axes.vector axes.ortho) (floor n) v
  · have hz (p : Bool) : Z.orderedLine x μ R b A U {a with parity := p} = 0 :=
      dite_eq_right (fun h => ha h.2)
    rw [hz, hz, zero_apply, zero_apply, norm_zero, norm_zero]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
    exact sq_nonneg _

/-- The charge is on the original clock block. The masks are disjoint
at fixed sign after grouping the two parity reads, and the two input
intervals are orthogonal. -/
theorem orderedLine_budget
    (contract : ∀ j hj side v, ‖U j hj side v‖ ≤ ‖v‖)
    (j : ℕ) (u : (Z.H j).E) (s : Finset Cell) :
    ∑ a ∈ s, ‖if ha : a.dyad = j then
        Z.orderedLine x μ R b A U a (cast (congrArg (fun k => (Z.H k).E) ha.symm) u)
          else 0‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  by_cases hj : Z.s.floor ≤ j
  · let v (side : Bool) := Z.markedInterval ⟨j,side,false,0⟩ u
    have h := lineMask_budget x μ j (fun side => U j hj side (v side))
      (Z.lineWeight x μ R b A U j u) (Z.orderedLine_parity x μ R b A U j hj u) s
    have side (p : Bool) : ‖U j hj p (v p)‖^2 ≤ ‖v p‖^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (contract j hj p _) 2
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_))
      (h.trans ((add_le_add (side true) (side false)).trans (Z.markedInterval_budget j u)))
    intro a _
    by_cases ha : a.dyad = j
    · rw [ite_eq_left ha]
      rfl
    · simp only [ite_eq_right ha, dite_eq_right ha, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  · refine le_trans (le_of_eq (Finset.sum_eq_zero ?_)) (sq_nonneg _)
    intro a _
    by_cases ha : a.dyad = j
    · subst j
      have hz : Z.orderedLine x μ R b A U a = 0 := dite_eq_right (fun h => hj h.1)
      simp only [dite_true, hz, zero_apply, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    · simp only [dite_eq_right ha, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

end QG.Scalar.Integration.RegisteredClockBlocks
