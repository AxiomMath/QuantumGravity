import QG.Canonical.InstalledSupply

/-! Transport one occupation decomposition to any finite set of axes. -/

noncomputable section
open scoped Classical
namespace QG.Scalar.Fields
open ScalarModel Canonical.InstalledSupply

variable {α β : Type} {H : Hilbert} {c : Constants} {x : Realized c} (e : β ≃ α)

theorem shift_reindex {q p : α → Amp} (h : Shift q p) : Shift (q ∘ e) (p ∘ e) := by
  refine ⟨fun i => h.1 (e i), fun i j => ?_⟩
  simpa only [Function.comp_apply, e.injective.eq_iff] using h.2 (e i) (e j)

def reindexColumns (T : Columns H (β → ℕ)) : Columns H (α → ℕ) where
  rem := T.rem
  V a := T.V (a ∘ e)
  orthogonal a b h := T.orthogonal _ _ fun he => h
    (funext fun i => by simpa using congrFun he (e.symm i))
  total := by
    refine T.total.mono (Submodule.span_mono ?_)
    intro y hy
    obtain ⟨b,v,rfl⟩ := Set.mem_iUnion.mp hy
    refine Set.mem_iUnion.mpr ⟨b ∘ e.symm, v, ?_⟩
    simp [Function.comp_assoc]

private theorem changeNumber_comp (a : α → ℕ) (i : α) (k : ℕ) :
    changeNumber a i k ∘ e = changeNumber (a ∘ e) (e.symm i) k := by
  funext j
  by_cases h : j = e.symm i
  · subst j
    simp [changeNumber]
  · have hn : e j ≠ i := fun he => h (e.eq_symm_apply.mpr he)
    simp [changeNumber, h, hn]

theorem reindex_ladder (T : Columns x.H (β → ℕ)) (J : Unitary x.H x.H)
    (Q P : Spectrum x.H) (i : α) (h : ladderAt T J Q P (e.symm i)) :
    ladderAt (reindexColumns e T) J Q P i := by
  intro a v
  simpa only [reindexColumns, changeNumber_comp, Function.comp_apply, Equiv.apply_symm_apply]
    using! h (a ∘ e) v

end QG.Scalar.Fields
