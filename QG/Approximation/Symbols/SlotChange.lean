import QG.Approximation.Symbols.Leading

/-! Unshaped changes of phase coordinates on each finite rectangle. An L² dual gives the left inverse after normalization, preserving each of the four field types. -/

noncomputable section
open Set Submodule
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel

variable {g s : ℕ} {p q : Modes}

def slotLabel (p : Modes) (i : Slot g s) := i.source (modeColumns g s p)

def phaseSpan (p : Modes) (g s : ℕ) :=
  span ℝ (range (slotLabel (g := g) (s := s) p))

theorem phaseSpan_mem {x : Slice} (h : x ∈ p.span g s) :
    (x,0) ∈ phaseSpan p g s ∧ (0,x) ∈ phaseSpan p g s := by
  rw [Modes.span] at h
  induction h using span_induction with
  | mem v hv =>
    rcases hv with ⟨i,rfl⟩|⟨j,rfl⟩
    · exact ⟨subset_span ⟨.ricci i,rfl⟩,subset_span ⟨.curvature i,rfl⟩⟩
    · exact ⟨subset_span ⟨.gradient j,rfl⟩,subset_span ⟨.velocity j,rfl⟩⟩
  | zero => exact ⟨zero_mem _,zero_mem _⟩
  | add u v _ _ hu hv =>
    exact ⟨by simpa using (phaseSpan p g s).add_mem hu.1 hv.1,
      by simpa using (phaseSpan p g s).add_mem hu.2 hv.2⟩
  | smul r v _ hv =>
    exact ⟨by simpa using (phaseSpan p g s).smul_mem r hv.1,
      by simpa using (phaseSpan p g s).smul_mem r hv.2⟩

theorem slot_expansion (h : q.span g s = p.span g s) (i : Slot g s) :
    ∃ r : Slot g s → ℝ, ∑ j, r j • slotLabel p j = slotLabel q i := by
  have ht (i : Fin g) : tensorSlot (q.tensor i) ∈ p.span g s :=
    h ▸ (show tensorSlot (q.tensor i) ∈ q.span g s from subset_span (Or.inl ⟨i,rfl⟩))
  have hs (i : Fin s) : scalarSlot (q.scalar i) ∈ p.span g s :=
    h ▸ (show scalarSlot (q.scalar i) ∈ q.span g s from subset_span (Or.inr ⟨i,rfl⟩))
  apply (mem_span_range_iff_exists_fun ℝ).mp
  cases i with
  | ricci i => exact (phaseSpan_mem (ht i)).1
  | curvature i => exact (phaseSpan_mem (ht i)).2
  | gradient i => exact (phaseSpan_mem (hs i)).1
  | velocity i => exact (phaseSpan_mem (hs i)).2

def dual (q : Modes) (i : Slot g s) : Label →ₗ[ℝ] ℝ where
  toFun v := flat (slotLabel q i).1 v.1 + flat (slotLabel q i).2 v.2
  map_add' u v := by simp only [flat_eq_inner,Prod.fst_add,Prod.snd_add,map_add,inner_add_right]; ring
  map_smul' r v := by
    simp only [flat_eq_inner,Prod.smul_fst,Prod.smul_snd,map_smul,real_inner_smul_right,
      RingHom.id_apply,smul_eq_mul]
    ring

theorem dual_value (q : Modes) (i : Slot g s) (v : Label) :
    dual q i v = flat (slotLabel q i).1 v.1 + flat (slotLabel q i).2 v.2 := rfl

@[simp] theorem flat_zero (x : Slice) : flat x 0 = 0 := by simp [flat_eq_inner]
@[simp] theorem zero_flat (x : Slice) : flat 0 x = 0 := by simp [flat_eq_inner]

theorem dual_field (p q : Modes) (i j : Slot g s) (h : dual q i (slotLabel p j) ≠ 0) :
    i.field = j.field := by
  cases i <;> cases j <;>
    simp [dual_value,slotLabel,Slot.source,modeColumns,Slot.field] at h ⊢

theorem dual_exact (ho : SplitOrtho q) (i j : Slot g s) :
    dual q i (slotLabel q j) = if i = j then 1 else 0 := by
  cases i <;> cases j <;>
    simp [dual_value,slotLabel,Slot.source,modeColumns,ho.1,ho.2,Fin.ext_iff]

abbrev MatrixOn (g s : ℕ) := Slot g s → Slot g s → ℝ

def ChangeOfSlots (p q : Modes) (H : MatrixOn g s) :=
  ∀ i, ∑ j, H i j • slotLabel p j = slotLabel q i

theorem ChangeOfSlots.inverse {H : MatrixOn g s} (h : ChangeOfSlots p q H) (ho : SplitOrtho q)
    (i j : Slot g s) : ∑ k, H i k * dual q j (slotLabel p k) = if i = j then 1 else 0 := by
  simp only [eq_comm (a := i) (b := j)]
  have he := congrArg (dual q j) (h i)
  simpa only [map_sum,map_smul,smul_eq_mul,dual_exact ho] using he

end QG.Approximation
