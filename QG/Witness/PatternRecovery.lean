import QG.Witness.ScalarLimits

/-! Recover all mixed words, including directions and slotless energies, from the
order-zero patterns on compact families. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Witness
open ScalarModel Cutoffs

variable {n : ℕ}

/-- Slot zero is reserved for energy, also when the input has no slots.
The first n slots that follow retain the original sample. The last n
hold the directions as generator labels with zero increment. -/
def expanded (z : Sample n) : Sample (n+n+1) :=
  (Fin.cons (0,0,⟨0,le_rfl⟩)
    (Fin.append z.1 (fun i : Fin n => ((z.1 i).2.1,0,(z.1 i).2.2))),
   Fin.cons 0 (Fin.append z.2 (fun _ : Fin n => 0)))

theorem expandedContinuous : Continuous (expanded (n := n)) := by
  apply Continuous.prodMk <;> apply continuous_pi <;> intro i <;>
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact continuous_const
    | succ j =>
      cases j using Fin.addCases <;>
        simp only [Fin.cons_succ, Fin.append_left, Fin.append_right] <;> fun_prop

def expandMark : Mark n → Fin (n+n+1) × Insertion
  | .energy => (0,.energy)
  | .disp i => ((Fin.castAdd n i).succ,.displacement)
  | .gen i => ((Fin.castAdd n i).succ,.generator)
  | .heat i => ((Fin.castAdd n i).succ,.heat)
  | .dir i => ((Fin.natAdd n i).succ,.generator)

variable {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar} {X : Values H}

theorem expandAction (D : Dynamics H hbar) (z : Sample n) (m : Mark n) :
    insertOp D (expanded z).1 (expanded z).2 (expandMark m) = action D z m := by
  rw [← markAction D (expanded z)]
  cases m <;> simp only [expandMark, mark, action, labelAt, expanded,
    Fin.cons_succ, Fin.append_left, Fin.append_right, zero_smul, add_zero]

theorem expandedColumn (h : Runs D X) (w : Mixed n) (z : Sample n) :
    ColumnAt D (w.map expandMark) (expanded z).1 [] (expanded z).2 (X n w z) := by
  change Targets.Evaluates ((w.map expandMark).map (insertOp D (expanded z).1 (expanded z).2))
    D.S.vacuum (X n w z)
  rw [List.map_map, show insertOp D (expanded z).1 (expanded z).2 ∘ expandMark =
    action D z from funext (expandAction D z)]
  exact h.evaluates w z

theorem sameEvaluation {V : List (PartialOp H)} {u v x : H.E}
    (h : Targets.Evaluates V u v) (g : Targets.Evaluates V u x) : v = x := by
  induction V generalizing v x with
  | nil => exact (show u = v from h).symm.trans g
  | cons T V ih =>
    obtain ⟨a,ha,rfl⟩ := h
    obtain ⟨b,hb,rfl⟩ := g
    exact congrArg T (Subtype.ext (ih ha hb))

theorem expandedValue (h : Runs D X) (w : Mixed n) (z : Sample n) {x : H.E}
    (hx : ColumnAt D (w.map expandMark) (expanded z).1 [] (expanded z).2 x) :
    x = X n w z :=
  sameEvaluation (H := H) hx (expandedColumn h w z)

variable {K : Hilbert} {Y : Values K} {E : Dynamics K hbar}
  {ι : Type} {l : Filter ι} {F : ι → Hilbert} {U : ∀ i, Unitary (F i) K}
  {A : ∀ i, Dynamics (F i) hbar} {V : ∀ i, Values (F i)}

theorem rawOfColumns (hx : ∀ᶠ i in l, Runs (A i) (V i)) (hy : Runs E Y)
    (h : UniformColumns l A E U) : RawLimit l U V Y := by
  intro n w B hB
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hx, h _ (w.map expandMark) [] [] [] (expanded '' B)
    (hB.image expandedContinuous) ε hε] with i hi hc z hz
  obtain ⟨u,_,x,_,_,_,hu,_,hu',_,he,_⟩ := hc (expanded z) (Set.mem_image_of_mem _ hz)
  rw [expandedValue hi w z hu, expandedValue hy w z hu'] at he
  rw [dist_comm,dist_eq_norm]
  exact he

theorem placedOfFit {c : Constants} {r : Regulator c} {C : Continuum c.hbar} {J : Placement r C}
    {X : FiniteValues r} {Z : Values C.H} (hx : FiniteRuns r X) (hz : Runs C.D Z)
    (fit : FullFit r C J) : placedLimit r C J X Z := by
  intro bg bs
  apply rawOfColumns _ hz (fit.finite bg bs).2.2.2
  exact .of_forall fun i => hx (site i) i.degree i.even i.later i.wall

end QG.Witness
