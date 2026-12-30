import QG.Cutoffs.RightFactor

/-! Each auxiliary direction is an ordinary generator in its own slot. This conversion also
covers words of energy letters with no parameters. The map on the parameter spaces
preserves compact tests. -/

noncomputable section
namespace QG.Cutoffs
open ScalarModel Construction

variable {n : ℕ}

def slots (z : Sample n) : Sample (n+n+1) :=
  (Fin.cons (0,0,⟨0,le_rfl⟩) (Fin.append z.1 (fun i => ((z.1 i).2.1,0,⟨0,le_rfl⟩))),
    Fin.cons 0 (Fin.append z.2 (fun _ => 0)))

theorem continuous_slots : Continuous (slots (n := n)) := by
  apply Continuous.prodMk <;> apply continuous_pi <;> intro i <;>
    induction i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact continuous_const
    | succ j =>
      induction j using Fin.addCases with
      | left => simp only [Fin.cons_succ,Fin.append_left]; fun_prop
      | right => simp only [Fin.cons_succ,Fin.append_right]; fun_prop

def position : Mark n → Fin (n+n+1) × Insertion
  | .energy => (0,.energy)
  | .gen j => ((j.castAdd n).succ,.generator)
  | .dir j => ((Fin.natAdd n j).succ,.generator)
  | .disp j => ((j.castAdd n).succ,.displacement)
  | .heat j => ((j.castAdd n).succ,.heat)

def pattern (w : Mixed n) : Pattern (n+n+1) := w.map position

variable {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar} {X : Values H} {v : H.E}

theorem positionAction (D : Dynamics H hbar) (z : Sample n) (m : Mark n) :
    action D (slots z) (mark (position m)) = action D z m := by
  cases m <;> simp only [position,mark,action,labelAt,slots,Fin.cons_succ,Fin.append_left,
    Fin.append_right,zero_smul,add_zero]

theorem Runs.slots (h : Runs D X v) (w : Mixed n) (z : Sample n) :
    X (n+n+1) ((pattern w).map mark) (Cutoffs.slots z) = X n w z := by
  have he := h.evaluates ((pattern w).map mark) (Cutoffs.slots z)
  rw [pattern,List.map_map,List.map_map,show (action D (Cutoffs.slots z) ∘ mark) ∘ position =
    action D z from funext (positionAction D z)] at he
  exact evalUnique he (h.evaluates w z)

variable {c : Constants} {p : Plan c} (V : Visits p) (a : Site) {d : ℕ} (hd : Even d)
    (t : Wall) (k : ℕ) (w : Mixed n) (z : Sample n)

include hd in
theorem Visits.imageSlots :
    V.images k a (d,t) (n+n+1) ((pattern w).map mark) (slots z) =
      V.images k a (d,t) n w z := by
  have he := (V.number a d hd t k _ ((pattern w).map mark)).2 (slots z)
  rw [(V.runs a d hd t).slots] at he
  exact Spectral.graphUnique he ((V.number a d hd t k _ w).2 z)

include hd in
theorem Visits.dampedSlots (β : Decay) :
    V.damped a (d,t) β k (n+n+1) ((pattern w).map mark) (slots z) =
      V.damped a (d,t) β k n w z := by
  ext x
  have he := V.dampedGraph a hd t β k _ ((pattern w).map mark) (slots z) x
  have hi := (V.dampedRuns a hd t β x).slots w z
  dsimp only [atInput] at hi
  rw [hi] at he
  exact Spectral.graphUnique he (V.dampedGraph a hd t β k _ w z x)

end QG.Cutoffs
