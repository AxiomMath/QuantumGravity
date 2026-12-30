import QG.Scalar.BlackHoles.Microscopic.Partners.Walk

/-! Volume V, cavity and mixer. The normalized split is carried by the
canonical common destination addresses, preserving its residual rank. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical

namespace QG.Scalar.Microscopic

variable {s : IdleLaw.Setting} {d : Mesh s}

theorem reflected_resident {I : Finset Bin} {m k : ℕ} {ν α : IdleLaw.Word}
    (hν : resident d m I ν k) (ha : α ≤ ν) :
    resident d (m - index α) I (ν - α) k := by
  have hs := index_split ha
  have hm := hν.2.1
  refine ⟨?_, by omega, ?_⟩
  · intro i hi
    apply hν.1
    rw [Finsupp.mem_support_iff] at hi ⊢
    intro hz
    exact hi (by simp [Finsupp.tsub_apply, hz])
  · rw [residual_index_preserved ha hν.2.1]
    exact hν.2.2

variable (D : Allocation d)

/-- Keep the same residual index at each destination. The first coordinate
is the body grid level and the last is the exterior word. -/
def contactAddress (m k : ℕ) (ν α : IdleLaw.Word) : Address :=
  (m - index α, D.label (D.I m) (m - index α) (ν - α) k, α)

theorem contactAddress_acceptable {m k : ℕ} {ν α : IdleLaw.Word}
    (hν : resident d m (D.I m) ν k) (ha : α ≤ ν) :
    acceptable d m (contactAddress D m k ν α) := by
  have hs := index_split ha
  have hm := hν.2.1
  refine ⟨by change m - index α + index α = m; omega, D.range _ _ _ _ (reflected_resident hν ha), ?_⟩
  intro i hi
  have hνi : i ∈ ν.support := Finsupp.mem_support_iff.mpr (fun hz =>
    Finsupp.mem_support_iff.mp hi (Nat.eq_zero_of_le_zero (hz ▸ ha i)))
  have hh := (D.bands m i).mp (hν.1 hνi)
  exact hh.1

theorem reached_axis_unique {m r k j : ℕ} {ν η : IdleLaw.Word}
    (hν : reaches D m ν k) (hη : reaches D m η j)
    (hνr : D.label (D.I m) m ν k = r) (hηr : D.label (D.I m) m η j = r) :
    ν = η ∧ k = j :=
  D.disjoint m m ν k η j hν.1 hη.1 (hνr.trans hηr.symm)

theorem amplitude_contactAddress (F : Barrier) {m k : ℕ} {ν α : IdleLaw.Word}
    (hν : reaches D m ν k) (ha : α ≤ ν) :
    amplitude D F m (D.label (D.I m) m ν k) (contactAddress D m k ν α) =
      emitted s F m ν α := by
  let r := D.label (D.I m) m ν k
  have he : ∃ y : IdleLaw.Word × ℕ, reaches D m y.1 y.2 ∧ D.label (D.I m) m y.1 y.2 = r :=
    ⟨(ν, k), hν, rfl⟩
  have hc := reached_axis_unique D (Classical.choose_spec he).1 hν
    (Classical.choose_spec he).2 (rfl : D.label (D.I m) m ν k = r)
  change IdleLaw.amplitude D F m r _ = _
  rw [IdleLaw.amplitude, dite_eq_left he]
  have hc' : Classical.choose he = (ν, k) := Prod.ext hc.1 hc.2
  simp only [hc', contactAddress]
  rw [ite_eq_left ⟨True.intro, contactAddress_acceptable D hν.1 ha⟩]

/-- Distinct words of the same debit in one incident column go to
distinct reflected coordinates even if their destination level agrees. -/
theorem same_debit_distinct_reflections {m k : ℕ} {ν α β : IdleLaw.Word}
    (hν : resident d m (D.I m) ν k) (ha : α ≤ ν) (hb : β ≤ ν)
    (hdebit : index α = index β) (hne : α ≠ β) :
    (contactAddress D m k ν α).2.1 ≠ (contactAddress D m k ν β).2.1 := by
  intro he
  have hα := reflected_resident hν ha
  have hβ := reflected_resident hν hb
  rw [← hdebit] at hβ
  have he' : D.label (D.I m) (m - index α) (ν - α) k =
      D.label (D.I m) (m - index α) (ν - β) k := by
    simpa only [contactAddress, ← hdebit] using he
  have hv := (D.disjoint m (m-index α) (ν-α) k (ν-β) k hα hβ he').1
  apply hne
  apply add_left_cancel (a := ν - α)
  rw [tsub_add_cancel_of_le ha]
  rw [hv, tsub_add_cancel_of_le hb]

end QG.Scalar.Microscopic
