import QG.Scalar.Dynamics.Einstein.MovingFrames.HighPairs
import QG.Scalar.Integration.Charts.ChartRestriction

/-! Transport the literal wait and insertion word across the restriction of the classical
chart. The physical graph and its constant are identical. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Integration.ChartRestriction
open private responseActualMarkLetters responseInverseLetter from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {c : Constants} {r : ℝ} {x : Realized c}
    (hr : 0 < r) (h : r ≤ x.Q.cutoff.chart.radius) (w : Field x)

private theorem restricted_word (l : List (ResponseLetter x)) :
    responseWordUnitary (fields x hr h w) 0 l = responseWordUnitary w 0 l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [responseWordUnitary,ih]
    cases a <;> rfl

private theorem restricted_insertion (v : x.H.E) (C : ℝ) (l : List (ResponseLetter x))
    (hl : ResponseWordInsertionBound w v C l) :
    ResponseWordInsertionBound (fields x hr h w) v C l := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    refine ⟨?_,ih hl.2⟩
    cases a with
    | inl => trivial
    | inr f =>
      change ∃ z, Graph (w.Φ f).operator (responseWordUnitary (fields x hr h w) 0 l v) z ∧ ‖z‖ ≤ C
      rw [restricted_word hr h w]
      exact hl.1

theorem ResponseCorePairs.restrict {s : TestsAtMarks} (hs : ResponseCorePairs w s) :
    ResponseCorePairs (fields x hr h w) s := by
  obtain ⟨C,hC,bound⟩ := hs
  refine ⟨C,hC,?_⟩
  intro L hL v hv y hy front rear f split
  have rev : responseInverseLetter (x := cut x hr h) = responseInverseLetter (x := x) := by
    funext a
    cases a <;> rfl
  have same : responseActualMarkLetters (fields x hr h w) L = responseActualMarkLetters w L := by
    funext a
    unfold responseActualMarkLetters
    rw [rev]
    rfl
  rw [same] at split
  obtain ⟨z,u,hz,hu,hn,hi⟩ := bound L hL v hv y hy front rear f split
  refine ⟨z,u,?_,hu,hn,restricted_insertion hr h w _ _ _ hi⟩
  exact (congrArg (fun U : Unitary x.H x.H => Graph (w.Φ f).operator (U v) z)
    (restricted_word hr h w rear)).mpr hz

end QG.Scalar.Fields
