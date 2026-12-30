import QG.Scalar.Laboratory.Resets.ResetGraphLowerRows
import QG.Scalar.Laboratory.Resets.ResetMemoryReindex

/-! The graph cost and unchanged tail in the original field and memory order. -/

noncomputable section
namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Recognition Witness Spectral
open private num from QG.Scalar.Laboratory.Resets.ResetHeadNumberGraph

variable {m k : ℕ}

/-- A fixed head operator amplified on the appended field modes, conjugated
by the coordinate permutation back to the original field and memory. -/
def resetReindexedRotation
    (C : Split (oscillatorSpace (m+4)) (oscillatorSpace k) (oscillatorSpace (m+4+k)))
    (U : Unitary (oscillatorSpace (m+4)) (oscillatorSpace (m+4))) :
    Unitary (oscillatorSpace (m+k+4)) (oscillatorSpace (m+k+4)) :=
  ((resetMemoryReindex m k).trans (pathLiftRotation C U)).trans (resetMemoryReindex m k).symm

set_option backward.isDefEq.respectTransparency false in
/-- In original field order every appended field lowering is unchanged up
to unitary transport. Only the finitely many head rows can change.
The first number bound is independent of the appended field count. -/
theorem resetReindexedRotation_graph
    (C : Split (oscillatorSpace (m+4)) (oscillatorSpace k) (oscillatorSpace (m+4+k)))
    (hV : C.pair (coordinateVacuum (m+4)) (coordinateVacuum k) = coordinateVacuum (m+4+k))
    (hW : ∀ (q p : Coord (m+4)) (u v : Coord k),
      C.left.pull (unitaryOp (H := oscillatorSpace (m+4)) (weylCoord 1 q p)) *
        C.right.pull (unitaryOp (H := oscillatorSpace k) (weylCoord 1 u v)) =
          unitaryOp (H := oscillatorSpace (m+4+k)) (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (U : Unitary (oscillatorSpace (m+4)) (oscillatorSpace (m+4)))
    {A : ℝ} (hA : 0 ≤ A)
    (hU : ∀ {x w}, Graph (num (m+4)) x w → ∃ y, Graph (num (m+4)) (U x) y ∧ ‖y‖ ≤ A * ‖w‖)
    {x w} (hw : Graph (num (m+k+4)) x w) :
    let V := resetReindexedRotation C U
    ∃ z, Graph (num (m+k+4)) (V x) z ∧ ‖z‖ ≤ (A + 1) * ‖w‖ ∧
      ∀ j : Fin k, coordinateGraphLower (Fin.castAdd 4 (Fin.natAdd m j)) z =
        V (coordinateGraphLower (Fin.castAdd 4 (Fin.natAdd m j)) w) := by
  intro V
  let E := resetMemoryReindex m k
  let Q := pathLiftRotation C U
  have hw' : Graph (num (m+4+k)) (E x) (E w) := (resetMemoryReindex_firstNumberGraph x w).mpr hw
  obtain ⟨y,hy,hyNorm⟩ := resetAmplified_firstNumberGraph C (joinedHermite_pair C hV hW)
    U Q (pathLiftRotation_pair C U) hA hU hw'
  let z := E.symm y
  have hEq₁ : E (V x) = Q (E x) := E.apply_symm_apply _
  have hEq₂ : E z = y := E.apply_symm_apply _
  have hz : Graph (num (m+k+4)) (V x) z := (resetMemoryReindex_firstNumberGraph (V x) z).mp (by
    change Graph (num (m+4+k)) (E (V x)) (E z)
    rw [hEq₁, hEq₂]
    exact hy)
  refine ⟨z, hz, ?_, fun j => ?_⟩
  · simpa only [z, E.symm.norm_map, E.norm_map] using hyNorm
  · apply E.injective
    let i := Fin.natAdd (m+4) j
    have hi : resetMemoryIndex m k i = Fin.castAdd 4 (Fin.natAdd m j) := resetMemoryIndex_tail j
    have hwRow := resetMemoryReindex_graphLower i hw
    have hzRow := resetMemoryReindex_graphLower i hz
    change coordinateGraphLower i (E w) = E (coordinateGraphLower (resetMemoryIndex m k i) w) at hwRow
    change coordinateGraphLower i (E z) = E (coordinateGraphLower (resetMemoryIndex m k i) z) at hzRow
    rw [hi] at hwRow hzRow
    have hVQ (u : (oscillatorSpace (m+k+4)).E) : E (V u) = Q (E u) := E.apply_symm_apply _
    rw [← hzRow, hEq₂, hVQ, ← hwRow]
    exact resetAmplified_appendedGraphLower C hV hW U j hw' hy

end QG.Scalar.Laboratory
