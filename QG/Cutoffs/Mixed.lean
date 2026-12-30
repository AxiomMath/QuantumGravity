import QG.Cutoffs.Words
import QG.Cutoffs.Weyl

/-! Iterated real derivatives on the successive operator domains. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Recognition

variable {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar} {n : ℕ}
    {X : Values H} {input : H.E}

theorem actionClosed (D : Dynamics H hbar) (z : Sample n) (m : Mark n) :
    (action D z m).IsClosed := by
  have hb (A : Op H) : (everywhere A).IsClosed := by
    change IsClosed ((everywhere A).graph : Set (H.E × H.E))
    rw [show ((everywhere A).graph : Set (H.E × H.E)) = {p | A p.1 = p.2} from
      Set.ext fun ⟨_,_⟩ => graphMem.symm.trans (everywhereGraph _)]
    exact isClosed_eq (by fun_prop) continuous_snd
  cases m with
  | heat | disp => exact hb _
  | energy | dir | gen => exact Spectral.multClosed _ Complex.measurable_ofReal

/-- Undo a field increment on a common graph input. -/
theorem undoField (hw : HalfStep D) {z f : Label} {t : ℝ} {x y a : H.E}
    (hy : Graph (D.field (z + t • f)).operator x y)
    (ha : Graph (D.field f).operator x a) :
    Graph (D.field z).operator x (y - t • a) := by
  have hv := fieldShift hw hy ha (-t)
  rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg] at hv
  exact hv

/-- Both the input and its derivative are tested in the two fields.
The moving graph is differentiated after subtracting its linear part. -/
theorem generatorDerivative (hw : HalfStep D) {z f : Label}
    {x dx y dy a da : ℝ → H.E} (hd : ∀ t, HasDerivAt x (dx t) t)
    (hy : ∀ t, Graph (D.field (z + t • f)).operator (x t) (y t))
    (ha : ∀ t, Graph (D.field f).operator (x t) (a t))
    (hdy : ∀ t, Graph (D.field (z + t • f)).operator (dx t) (dy t))
    (hda : ∀ t, Graph (D.field f).operator (dx t) (da t))
    (cy : Continuous dy) (ca : Continuous da) :
    HasDerivAt y (dy 0 + a 0) 0 := by
  have h₁ := closedDerivative (A := (D.field z).operator)
    (Spectral.multClosed _ Complex.measurable_ofReal) hd
    (fun t => undoField hw (hy t) (ha t)) (fun t => undoField hw (hdy t) (hda t))
    (cy.sub (continuous_id.smul ca)) 0
  have h₂ := closedDerivative (Spectral.multClosed _ Complex.measurable_ofReal) hd ha hda ca 0
  have h₃ : HasDerivAt (fun t => t • a t) (a 0) 0 := by
    simpa only [zero_smul, zero_add, one_smul] using (hasDerivAt_id' (0 : ℝ)).fun_smul h₂
  simpa only [zero_smul, sub_zero, sub_add_cancel] using h₁.fun_add h₃

/-- Derivatives at arbitrary increments along the same real line. -/
theorem atIncrement {u v : Sample n → H.E} {i : Fin n}
    (h : ∀ z, HasDerivAt (fun t => u (along z i t)) (v z) 0) (z : Sample n) (s : ℝ) :
    HasDerivAt (fun t => u (along z i t)) (v (along z i s)) s := by
  simpa only [Function.comp_def, alongAdd, add_sub_cancel, add_sub_cancel_left,
    add_sub_cancel_right, one_smul, Pi.sub_apply] using
    (h (along z i s)).scomp_of_eq s ((hasDerivAt_id' s).sub_const s) (sub_self _).symm

theorem Runs.heat (h : Runs D X input) (j : Fin n) (w : Mixed n) (z : Sample n) :
    X n (.heat j :: w) z = flight D (z.1 j).2.2 (z.2 j) (X n w z) :=
  ((everywhereGraph _).mp (h.step n (.heat j) w z)).symm

theorem Runs.disp (h : Runs D X input) (j : Fin n) (w : Mixed n) (z : Sample n) :
    X n (.disp j :: w) z = D.S.act (.disp (labelAt z j)) (X n w z) :=
  ((everywhereGraph _).mp (h.step n (.disp j) w z)).symm

theorem Runs.prefixDerivative (h : Runs D X input) (hw : HalfStep D)
    (m : Mark n) (i : Fin n) (w : Mixed n) (L : Terms n) (z : Sample n)
    (hd : ∀ s, HasDerivAt (fun t => X n w (along z i t)) (combine X L (along z i s)) s) :
    HasDerivAt (fun t => X n (m :: w) (along z i t))
      (combine X (prepend m L) z + combine X (variation hbar i w m) z) 0 := by
  have fixed (b : Mark n) (eq : ∀ t, action D (along z i t) b = action D z b) :
      HasDerivAt (fun t => X n (b :: w) (along z i t)) (combine X (prepend b L) z) 0 := by
    simpa only [alongZero] using closedDerivative (actionClosed D z b) hd
      (y := fun t => X n (b :: w) (along z i t))
      (fun s => eq s ▸ h.step n b w (along z i s))
      (fun s => eq s ▸ h.combineGraph b L (along z i s)) (h.alongTerms _ z i) 0
  cases m with
  | energy => simpa only [variation, combineNil, add_zero] using fixed .energy (fun _ => rfl)
  | dir j => simpa only [variation, combineNil, add_zero] using fixed (.dir j) (fun _ => rfl)
  | gen j =>
    by_cases hj : j = i
    · subst j
      have hg (s : ℝ) : action D (along z i s) (.gen i) =
          (D.field (labelAt z i + s • (z.1 i).2.1)).operator := by rw [action, alongLabel]
      have hv := generatorDerivative hw (z := labelAt z i) (f := (z.1 i).2.1) hd
        (y := fun t => X n (.gen i :: w) (along z i t))
        (a := fun t => X n (.dir i :: w) (along z i t))
        (fun s => hg s ▸ h.step n (.gen i) w (along z i s))
        (fun s => h.step n (.dir i) w (along z i s))
        (fun s => hg s ▸ h.combineGraph (.gen i) L (along z i s))
        (fun s => h.combineGraph (.dir i) L (along z i s))
        (h.alongTerms (prepend (.gen i) L) z i) (h.alongTerms _ z i)
      simpa only [alongZero, variation, ↓reduceIte, combineCons, one_smul, combineNil, add_zero]
        using hv
    · simpa only [variation, hj, ↓reduceIte, combineNil, add_zero] using
        fixed (.gen j) (fun s => by rw [action, action, alongOther z hj])
  | heat j =>
    by_cases hj : j = i
    · subst j
      have ht : Graph D.energy.operator (flight D (z.1 i).2.2 (z.2 i) (X n w (along z i 0)))
          (X n (.energy :: .heat i :: w) z) := by
        rw [alongZero, ← h.heat]
        exact h.step _ .energy _ _
      have hv := flightDerivative (hd 0) ht
      have he := (everywhereGraph (flight D (z.1 i).2.2 (z.2 i))).mp
        (h.combineGraph (.heat i) L z)
      rw [alongZero, he] at hv
      simp only [variation, ↓reduceIte, combineCons, combineNil, add_zero]
      simp_rw [h.heat, along, Pi.add_apply, Pi.single_eq_same]
      exact hv
    · simpa only [variation, hj, ↓reduceIte, combineNil, add_zero] using
        fixed (.heat j) (fun s => by simp [action, along, hj])
  | disp j =>
    by_cases hj : j = i
    · subst j
      have ht : Graph (D.field (z.1 i).2.1).operator (X n w (along z i 0))
          (X n (.dir i :: w) z) := by
        rw [alongZero]
        exact h.step _ (.dir i) _ _
      have hu : Graph (D.field (z.1 i).2.1).operator
          (D.S.act (.disp (labelAt z i)) (X n w (along z i 0)))
          (X n (.dir i :: .disp i :: w) z) := by
        rw [alongZero, ← h.disp]
        exact h.step _ (.dir i) _ _
      have hv := displacementDerivative hw (hd 0) ht hu
      have he : D.S.act (.disp (labelAt z i)) (combine X L z) =
          combine X (prepend (.disp i) L) z :=
        (everywhereGraph _).mp (h.combineGraph (.disp i) L z)
      rw [alongZero, he] at hv
      simp only [variation, ↓reduceIte, combineCons, combineNil, add_zero]
      simp_rw [h.disp, alongLabel]
      exact hv
    · simpa only [variation, hj, ↓reduceIte, combineNil, add_zero] using
        fixed (.disp j) (fun s => by rw [action, action, alongOther z hj])

theorem Runs.derivative (h : Runs D X input) (hw : HalfStep D) (i : Fin n) (w : Mixed n)
    (z : Sample n) :
    HasDerivAt (fun t => X n w (along z i t)) (combine X (first hbar i w) z) 0 := by
  induction w generalizing z with
  | nil =>
    simp only [h.start, first, combineNil]
    exact hasDerivAt_const _ _
  | cons m w ih =>
    rw [first, combineAppend]
    exact h.prefixDerivative hw m i w _ z (atIncrement ih z)

theorem combineScale (X : Values H) (L : Terms n) (c : ℂ) (z : Sample n) :
    combine X (L.map fun b => (c * b.1, b.2)) z = c • combine X L z := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rcases a with ⟨a,w⟩
    simp only [List.map_cons, combineCons, ih, smul_add, mul_smul]

theorem Runs.expandDerivative (h : Runs D X input) (hw : HalfStep D)
    (i : Fin n) (L : Terms n) (z : Sample n) :
    HasDerivAt (fun t => combine X L (along z i t)) (combine X (expand hbar i L) z) 0 := by
  induction L with
  | nil => exact hasDerivAt_const _ _
  | cons a L ih =>
    rcases a with ⟨a,w⟩
    rw [show expand hbar i ((a,w) :: L) =
      ((first hbar i w).map fun b => (a * b.1, b.2)) ++ expand hbar i L from rfl,
      combineAppend, combineScale]
    simp only [combineCons]
    exact ((h.derivative hw i w z).const_smul a).fun_add ih

/-- Every derivative list, in order, including shared and repeated parameters. The
induction is on the actual strong derivative predicate. -/
theorem Runs.mixed (h : Runs D X) (hw : HalfStep D) (w : Pattern n)
    (d : List (Fin n)) (z : Sample n) :
    ColumnAt D w z.1 d z.2 (combine X (derivatives hbar w d) z) := by
  induction d generalizing z with
  | nil =>
    simp only [derivatives, combineCons, combineNil, add_zero, one_smul]
    exact h.column w z
  | cons i d ih =>
    exact ⟨_, h.expandDerivative hw i (derivatives hbar w d) z, fun t => ih (along z i t)⟩

end QG.Cutoffs
