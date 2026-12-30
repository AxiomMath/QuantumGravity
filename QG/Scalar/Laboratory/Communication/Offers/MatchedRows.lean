import QG.Scalar.Laboratory.Communication.Offers.DatedRows

/-! Two meters are compared on rows with the same date and decision. -/

noncomputable section
open Set

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel

/-- The zero rows match, and acceptance or rejection rows match at the same date. -/
def MatchedRows {H : Hilbert} (T' T : MeterWriter H) (n : ℕ) (L : ℝ)
    (P Q : Op H) : Prop :=
  (P = 0 ∧ Q = 0) ∨ ∃ t ∈ Icc (-L) (4 * L),
    (P = T'.accept n L t ∧ Q = T.accept n L t) ∨
    (P = T'.reject n L t ∧ Q = T.reject n L t)

theorem MatchedRows.mem_rows {H : Hilbert} {T' T : MeterWriter H} {n : ℕ} {L : ℝ}
    {P Q : Op H} (h : MatchedRows T' T n L P Q) :
    P ∈ T'.rows n L ∧ Q ∈ T.rows n L := by
  rcases h with ⟨rfl, rfl⟩ | ⟨t, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨mem_insert _ _, mem_insert _ _⟩
  · exact ⟨Or.inr (Or.inl ⟨t, ht, rfl⟩), Or.inr (Or.inl ⟨t, ht, rfl⟩)⟩
  · exact ⟨Or.inr (Or.inr ⟨t, ht, rfl⟩), Or.inr (Or.inr ⟨t, ht, rfl⟩)⟩

end QG.Scalar.Measurements.Laboratory
