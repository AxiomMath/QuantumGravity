import QG.ScalarModel.WordFit
import QG.Recognition.Columns
import QG.Recognition.Energy
import QG.Recognition.Fourier

/-! Bounded word column limits from the order-zero compact column estimates. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Construction
open QG.ScalarModel

variable {H : Hilbert} {hbar : ℝ} {d n : ℕ}

private def slotInsertion : Slot Label d n → Insertion
  | .fixed (.disp _) | .disp _ => .displacement
  | .fixed (.wait _) | .wait _ => .heat

private def slotLabel (z : Fin d → Label) : Slot Label d n → Label
  | .fixed (.disp b) => b
  | .disp j => z j
  | .fixed (.wait _) | .wait _ => 0

private def slotDate (t : Fin n → ℝ) : Slot Label d n → ℝ
  | .fixed (.wait b) => b
  | .wait j => t j
  | .fixed (.disp _) | .disp _ => 0

private def filledSlot (z : Fin d → Label) (t : Fin n → ℝ) : Slot Label d n → Letter Label
  | .fixed b => b
  | .disp j => .disp (z j)
  | .wait j => .wait (t j)

private def boundedPattern (p : List (Slot Label d n)) : Pattern p.length :=
  List.ofFn fun j => (j, slotInsertion p[j.val])

private def boundedParams (p : List (Slot Label d n)) (z : Fin d → Label) : Params p.length :=
  fun j => (slotLabel z p[j.val], 0, ⟨0, by simp⟩)

private def boundedDates (p : List (Slot Label d n)) (t : Fin n → ℝ) : Fin p.length → ℝ :=
  fun j => slotDate t p[j.val]

private theorem continuousSlotDate (b : Slot Label d n) :
    Continuous fun t : Fin n → ℝ => slotDate t b := by
  cases b with
  | fixed b => cases b <;> exact continuous_const
  | disp _ => exact continuous_const
  | wait j => exact continuous_apply j

private theorem imaginaryHeatScalar (hbar t : ℝ) :
    (fun e : ℝ => Complex.exp (-(0 + Complex.I * (t / hbar : ℝ)) * (max 0 e : ℝ))) =
      forward hbar t ∘ max 0 := by
  funext e
  simp only [zero_add, Function.comp_apply, forward, Complex.ofReal_mul, Complex.ofReal_div]
  congr 1
  ring

private theorem boundedClampedForward (D : Dynamics H hbar) (t : ℝ) :
    D.energy.bounded (forward hbar t ∘ max 0) =
      (D.S.act (.wait t)).toLinearIsometry.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro v
  change D.energy.bounded _ v = D.S.act (.wait t) v
  rw [D.wait]
  have hforward := QG.Recognition.forwardBB hbar t
  obtain ⟨bound, hbound⟩ := hforward.2
  have hclamped : IsBoundedBorel (forward hbar t ∘ max 0) :=
    ⟨hforward.1.comp (by fun_prop), bound, fun e => hbound (max 0 e)⟩
  apply QG.Recognition.boundedCongr D.energy hclamped hforward
  filter_upwards [QG.Recognition.positiveAE D.positive v] with e he
  simp [max_eq_right he]

private theorem insertBoundedSlot (D : Dynamics H hbar) (p : List (Slot Label d n))
    (z : Fin d → Label) (t : Fin n → ℝ) (j : Fin p.length) :
    insertOp D (boundedParams p z) (boundedDates p t) (j, slotInsertion p[j.val]) =
      everywhere (D.S.act (filledSlot z t p[j.val])).toLinearIsometry.toContinuousLinearMap := by
  simp only [insertOp, boundedParams, boundedDates, smul_zero, add_zero]
  generalize p[j.val] = b
  cases b with
  | fixed b =>
    cases b with
    | disp b => rfl
    | wait b =>
      simp only [slotInsertion, slotDate, filledSlot]
      rw [imaginaryHeatScalar, boundedClampedForward]
  | disp j => rfl
  | wait j =>
    simp only [slotInsertion, slotDate, filledSlot]
    rw [imaginaryHeatScalar, boundedClampedForward]

private theorem boundedPatternOps (D : Dynamics H hbar) (p : List (Slot Label d n))
    (z : Fin d → Label) (t : Fin n → ℝ) :
    (boundedPattern p).map (insertOp D (boundedParams p z) (boundedDates p t)) =
      (fill p z t).map
        (fun b => everywhere (D.S.act b).toLinearIsometry.toContinuousLinearMap) := by
  have hfill : fill p z t = p.map (filledSlot z t) := by
    unfold fill
    apply List.map_congr_left
    intro b _
    cases b <;> rfl
  rw [boundedPattern, List.map_ofFn, hfill, List.map_map, ← List.ofFn_getElem_eq_map]
  congr 1
  funext j
  exact insertBoundedSlot D p z t j

private theorem evaluatesBoundedWord (D : Dynamics H hbar) (w : Word Label) (v : H.E) :
    QG.Targets.Evaluates
        (w.map (fun b => everywhere (D.S.act b).toLinearIsometry.toContinuousLinearMap))
        D.S.vacuum v ↔ D.S.column w = v := by
  induction w generalizing v with
  | nil => rfl
  | cons b w ih =>
    constructor
    · rintro ⟨x, hx, hv⟩
      have hcolumn := (ih (x : H.E)).mp hx
      change D.S.act b (x : H.E) = v at hv
      change D.S.act b (D.S.column w) = v
      rw [hcolumn, hv]
    · intro hv
      exact ⟨⟨D.S.column w, Submodule.mem_top⟩, (ih _).mpr rfl, hv⟩

private theorem evaluatesBoundedPattern (D : Dynamics H hbar) (p : List (Slot Label d n))
    (z : Fin d → Label) (t : Fin n → ℝ) (v : H.E) :
    ColumnAt D (boundedPattern p) (boundedParams p z) [] (boundedDates p t) v ↔
      D.S.column (fill p z t) = v := by
  rw [ColumnAt, boundedPatternOps]
  exact evaluatesBoundedWord D (fill p z t) v

/-- The order-zero comparison supplies uniform convergence of bounded word columns
on every compact set of dates. -/
theorem columnLimitsOfUniformColumns {hbar : ℝ} {A : Arrays hbar} {C : Continuum hbar}
    {U : ∀ i, Unitary (A.H i) C.H}
    (h : UniformColumns A.grid.tail (fun i => (A.osc i).dyn) C.D U) :
    QG.Recognition.ColumnLimits A.net C.D.S U := by
  intro d n p z T hT
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let parameter : (Fin n → ℝ) → Params p.length × (Fin p.length → ℝ) :=
    fun t => (boundedParams p z, boundedDates p t)
  have hparameter : Continuous parameter :=
    continuous_const.prodMk (continuous_pi fun j => continuousSlotDate p[j.val])
  have hcompact : IsCompact (parameter '' T) := hT.image hparameter
  filter_upwards
    [h p.length (boundedPattern p) (boundedPattern p) [] [] (parameter '' T) hcompact ε hε]
    with i hi t ht
  obtain ⟨u, _, x, _, _, _, hu, _, hx, _, hux, _, _, _, _⟩ :=
    hi (parameter t) (Set.mem_image_of_mem parameter ht)
  have hu' := (evaluatesBoundedPattern (A.osc i).dyn p z t u).mp hu
  have hx' := (evaluatesBoundedPattern C.D p z t x).mp hx
  change dist (C.D.S.column (fill p z t))
    (U i ((A.osc i).dyn.S.column (fill p z t))) < ε
  rw [dist_comm, dist_eq_norm, hu', hx']
  exact hux

end QG.Construction
