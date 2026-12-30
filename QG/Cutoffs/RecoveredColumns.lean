import QG.Cutoffs.Slots

/-! Recovery from order-zero comparisons. Use the direction slots and recover the actual
placed limit together with the domains. Only eventual source runs are needed. -/

noncomputable section
open Filter
namespace QG.Cutoffs
open ScalarModel

variable {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar}

private theorem slotEvaluation {n : ℕ} {w : Mixed n} {z : Sample n} {x : H.E}
    (h : ColumnAt D (pattern w) (slots z).1 [] (slots z).2 x) :
    Targets.Evaluates (w.map (action D z)) D.S.vacuum x := by
  change Targets.Evaluates ((w.map position).map (insertOp D (slots z).1 (slots z).2))
    D.S.vacuum x at h
  have he : insertOp D (slots z).1 (slots z).2 ∘ position = action D z := by
    funext m
    rw [Function.comp_apply,← markAction D (slots z),positionAction]
  rwa [List.map_map,he] at h

theorem recoverColumns {ι : Type} {f : Filter ι} [f.NeBot] {F : ι → Hilbert}
    {A : ∀ i, Dynamics (F i) hbar} {U : ∀ i, Unitary (F i) H}
    {X : ∀ i, Values (F i)} (hx : ∀ᶠ i in f, Runs (A i) (X i))
    (hc : UniformColumns f A D U) : ∃ Z, Runs D Z ∧ RawLimit f U X Z := by
  have evaluated (n) (w : Mixed n) (z : Sample n) :
      ∃ x, Targets.Evaluates (w.map (action D z)) D.S.vacuum x := by
    obtain ⟨_,h⟩ := (hc _ (pattern w) [] [] [] {slots z} isCompact_singleton 1 one_pos).exists
    obtain ⟨_,_,x,_,_,_,_,_,hv,_⟩ := h (slots z) rfl
    exact ⟨x,slotEvaluation hv⟩
  choose Z hz using evaluated
  have hr : RawLimit f U X Z := by
    intro n w K hK
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
    filter_upwards [hx,hc _ (pattern w) [] [] [] (slots '' K)
      (hK.image continuous_slots) ε he] with i hi ht z h
    obtain ⟨_,_,_,_,_,_,hu,_,hv,_,hd,_⟩ := ht (slots z) (Set.mem_image_of_mem _ h)
    rw [evalUnique (slotEvaluation hu) (hi.evaluates w z),
      evalUnique (slotEvaluation hv) (hz n w z)] at hd
    rw [dist_comm,dist_eq_norm]
    exact hd
  refine ⟨Z,⟨fun n z => (show D.S.vacuum = Z n [] z from hz n [] z).symm,?_,?_⟩,hr⟩
  · intro n m w z
    obtain ⟨a,ha,he⟩ := hz n (m::w) z
    rw [evalUnique (hz n w z) ha]
    exact ⟨a.property,he⟩
  · intro n w K hK
    exact (hr n w K hK).continuousOn (hx.frequently.mono fun i hi =>
      (U i).continuous.comp_continuousOn (hi.regular n w K hK))

end QG.Cutoffs
